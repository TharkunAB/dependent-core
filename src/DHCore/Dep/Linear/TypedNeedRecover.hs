{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Complete 27-constructor 'MultAppTree' recovery, evaluation-usage type
alignment, live Solo let lifting, and spent-One-let administrative lifting
under 'NeedEvalUse'.

See Note [Complete MultAppTree recovery and spent-let lifting].
-}
module DHCore.Dep.Linear.TypedNeedRecover (
    -- * Usage context equality and sub-context decision
    eqUsageCtx,
    checkSubCtx,

    -- * Complete MultAppTree recovery and type alignment
    RecoveredMultTree (..),
    recoverFullMultAppTreeAligned,
    recoverFullMultAppTree,
    recoverMultTreeBudget,
    recoverMultOrdArms,
    recoverMultRetainedArms,
    recoverMultLitArmsFull,
    recoverMultSlotsFull,
    matchNeedEvalType,
    ConAppEq (..),
    tConAppInjKArgs,

    -- * Live Solo let lifting
    preserveNeedLiftCaseSoloTree,

    -- * Spent One-let administrative lifting under NeedEvalUse
    preserveNeedLiftSpentApp,
    preserveNeedLiftSpentAppR,
    preserveNeedLiftSpentTApp,
    preserveNeedLiftSpentCoApp,
    preserveNeedLiftSpentCoAppR,
    preserveNeedLiftSpentSizeOrdApp,
    preserveNeedLiftSpentCase,
    preserveNeedLiftSpentCaseMatch,
    preserveNeedLiftSpentCaseLit,
    preserveNeedLiftSpentCaseSolo,
    preserveNeedLiftSpentIntAddLeft,
    preserveNeedLiftSpentIntAddRight,
) where

import DHCore.Arith (LE (LEZero))
import DHCore.Dep.AppendixC.Determinacy (CoEndsEq (CoEndsEq), coUnique, rcoUnique, subMultUnique, tyUnique)
import DHCore.Dep.AppendixC.Scoping (ScopedU (SUNode, SUNom), ScopedUs (SUsCons), tyTypeScopedU)
import DHCore.Dep.Context (Insert (InsS, InsZ), kindOfD, lookupEntryUnique, tConSpineConApp, typeOfD)
import DHCore.Dep.Eq (eqKind, eqTy)
import DHCore.Dep.EraseThm.CallByNeed (NeedStep (NLiftApp, NLiftCase, NLiftCaseLit, NLiftCoApp, NLiftIntAddLeft, NLiftIntAddRight, NLiftUnbox))
import DHCore.Dep.EraseThm.Step (RValue, eraseShift, eraseShiftEs, eraseTerm (..))
import DHCore.Dep.Fresh (
    FreshTy,
    LetIndexOk (LetIndexFresh, LetIndexMany),
    TypeUnusedE (TUApp, TUCase, TUCaseLit, TUCaseMatch, TUCaseSolo, TUCoApp, TUCoAppR, TUIntAdd, TUSizeOrdApp, TUTApp),
    freshShiftedCo,
    freshShiftedE,
    freshShiftedEs,
    freshShiftedRCo,
    freshShiftedSizeOrd,
    freshShiftedTy,
    freshToTypeUnusedE,
    freshToTypeUnusedEs,
 )
import DHCore.Dep.Lemmas (shiftShiftTy)
import DHCore.Dep.Linear.Mult (
    Mult (MMany, MOne),
    SubMult (SMRefl),
    Usage (UMult, UZero),
    checkSubUsage,
    eqUsage,
    mMul (..),
    shiftUsage (..),
    subUsageScaleBF,
    uAddZeroL,
    uAddZeroR,
    uScale (..),
 )
import DHCore.Dep.Linear.Preserve (sameLenR, scaleZeroCtx, uScaleZeroEq)
import DHCore.Dep.Linear.TypedNeed (
    CheckedMultAppTree (CheckedMultAppTree),
    ErasedBetaForm (ErasedBetaBase),
    LitBranchForm (LitBranchAdd, LitBranchValue, LitBranchVar),
    LiveLet (LiveLet),
    LiveNeedStep (LiveNeedStep),
    MultAppTree (..),
    MultLitArms (MultLitArm, MultLitDefault),
    MultOrdArms (MultOrdCons, MultOrdEmpty, MultOrdOne),
    MultRetainedArms (MultRetainedCons, MultRetainedConsGadt, MultRetainedEmpty, MultRetainedOne, MultRetainedOneGadt),
    MultSlots (..),
    checkMultAppTree,
    checkScopedMult,
    floatedLetGrade (..),
    liftAppLowerShift,
    liftLetBudget,
    liftLetProduct,
    multLitArmsUsage,
    multOrdArmsUsage,
    multTreeUsage,
    weakenGrade,
 )
import DHCore.Dep.Linear.TypedNeedPreserve (
    NeedEvalStep (NeedEvalStep),
    NeedEvalUse (..),
    needEvalUseLen,
 )
import DHCore.Dep.Linear.TypedNeedWeaken (
    checkShiftUsageCtxId,
    weakenMultAppTreeZero,
    weakenMultLitArms,
    weakenMultOrdArms,
 )
import DHCore.Dep.Linear.TypedUsage (
    MultOfTy (MOMany, MOOne),
    TypedAltsRUsageOk (TARUCons, TARUConsGadt, TARUEmpty, TARUOne, TARUOneGadt),
    TypedAltsUsageOk (TAUCons, TAUEmpty, TAUOne),
    TypedLitAltsUsageOk (TLUCons, TLUNil),
    TypedSlotsUsageOk (..),
    TypedUsageOk (..),
    letIndexToTermVarOk,
    typedAltsUsageLen,
    typedLitAltsUsageLen,
    typedUsageBF,
    typedUsageLen,
 )
import DHCore.Dep.Linear.Usage (
    BotFreeCtx (BFCCons),
    SameLen (SameLenCons),
    SubCtx (SCCons, SCNil),
    addCtx (..),
    addCtxLen,
    addCtxZeroL,
    scaleCtx (..),
    scaleCtxLen,
    subCtxRefl,
    supCtx (..),
    supCtxLen,
    zeroCtx (..),
    zeroCtxLen,
 )
import DHCore.Dep.LocalContext (WfCtx (ExtendCtx), WfEntry (NomEntry, RepEntry, RetEntry, SizeOrdEntry, TermEntry, TypeEntry))
import DHCore.Dep.Logical.WkInst (shiftTyInstCo, shiftTyInstRCo, shiftTyInstTm)
import DHCore.Dep.Prim (PrimLit (LInt), PrimTy (PInt), Signed)
import DHCore.Dep.PrimCase (validKeys (..))
import DHCore.Dep.Retained (lowerFresh)
import DHCore.Dep.Sig (AlgEq (AlgEq), Con (MkCon), Is (Is), LookupAlg, Sig, Slot (SEq, SEqR, SEx, SField, SPrimField, SSizeOrd), fieldsOfDisjointNonVanilla, lookupAlgUnique, lookupUnique, lookupVal)
import DHCore.Dep.StepLemmas (shiftApplyTyArgs, shiftWitnessInst)
import DHCore.Dep.Syntax (Arg (ArgCo, ArgTy), Co, Expr (..), KTyClass (KClassSort), KType, KVal, Kind (KTy), LevityVal (LevLifted), MatchFlag (Unmatchable), RArg (RANom, RARep, RASizeOrd), RCo, SizeOrdEv, SortTyCon (SortType), TermMode (ModeP), Ty (..), TypeHeadLifted, appendTys (..), applyTyArgs (..), instCo (..), instRCo (..), instTm (..), instTy (..), lowerTy (..), reflect (..), revTys (..), shiftCo (..), shiftE (..), shiftEs (..), shiftRCo (..), shiftSizeOrd (..), shiftTy (..), shiftTys (..), substParamsD (..), tConApp (..), tConSpineAcc (..), tyArgs (..), unmatchableTy (..))
import DHCore.Dep.Typing (AltsOk, AltsOkM (..), AltsROk, AltsROkM (..), CoHas, Entry (..), HasKind (KMultMany, KMultOne), HasType, HasTypeM (..), KArgs (KArgsCons, KArgsNil), LitBranches, LitBranchesM (..), RCoHas, RuntimeType (RuntimeType), SizeOrdHas, SlotsOk, SlotsOkM (..), SoloArmMult (SoloMany, SoloOne), SomeRuntimeType (SomeRuntimeType), lenCtx (..), liftedResult, primitiveResult)
import DHCore.Dep.Weaken (algConsVal, coWk, kindWk, rcoWk, runtimeWk, sizeOrdWk, tyWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Complete MultAppTree recovery and spent-let lifting]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Automatic call-by-need stepping needs two facilities beyond single-rule
preservation:

1. Full 'MultAppTree' recovery across all 27 constructors (including
   'ECase', 'ECaseR', and arbitrarily nested 'ESizeOrdLam'), together
   with 'matchNeedEvalType' to align 'HasType' and 'NeedEvalUse' across
   'ELet' boundaries.
2. Spent-One-let administrative lifting ('preserveNeedLiftSpent*').
   When a One let is dereferenced inside a frame (for example in the
   function position of an application), it transitions to 'NEUSpent'
   with slot 0 at 'UZero'. Once its body reaches a value, the spent
   let must still float out of the enclosing frame via 'NLift*'.
   Because slot 0 is already 'UZero', the floated let keeps grade
   'TMultOne' and remains 'NEUSpent' without rescaling or re-checking
   its evaluated RHS.
-}

-- ---------------------------------------------------------------------------
-- 1. Usage context equality, sub-context decision, and MultAppTree recovery
-- ---------------------------------------------------------------------------

-- | Decide propositional equality of two usage contexts.
eqUsageCtx :: foreach (d1 :: List Usage) (d2 :: List Usage) -> Maybe (d1 :~: d2)
eqUsageCtx [] [] = Just Refl
eqUsageCtx (u : us) (v : vs) = case (eqUsage u v, eqUsageCtx us vs) of
    (Just Refl, Just Refl) -> Just Refl
    _ -> Nothing
eqUsageCtx _ _ = Nothing

-- | Decide pointwise sub-usage between two usage contexts.
checkSubCtx :: foreach (d1 :: List Usage) (d2 :: List Usage) -> Maybe (SubCtx d1 d2)
checkSubCtx [] [] = Just SCNil
checkSubCtx (u : us) (v : vs) = case (checkSubUsage u v, checkSubCtx us vs) of
    (Just su, Just rest) -> Just (SCCons u v su rest)
    _ -> Nothing
checkSubCtx _ _ = Nothing

-- | A 'MultAppTree' recovered within an outer usage budget @bound@.
type RecoveredMultTree :: Sig -> List Entry -> Expr -> Ty -> List Usage -> Type
data RecoveredMultTree sig g e a bound where
    RecoveredMultTree ::
        MultAppTree sig g e a d ->
        SubCtx d bound ->
        RecoveredMultTree sig g e a bound

-- | Recognize binder-free literal branch forms.
litBranchForm :: foreach (e :: Expr) -> Maybe (LitBranchForm e)
litBranchForm (EVar x) = Just (LitBranchVar x)
litBranchForm (ELit _) = Just LitBranchValue
litBranchForm (EIntAdd _ f x) = case (litBranchForm f, litBranchForm x) of
    (Just lf, Just lx) -> Just (LitBranchAdd lf lx)
    _ -> Nothing
litBranchForm _ = Nothing

-- | Align nominal cast endpoints by coercion determinacy.
recoverFullCast ::
    foreach (sig :: Sig) (g :: List Entry) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g body a ->
    CoHas sig g co a b ->
    CoHas sig g co c d ->
    TypedUsageOk sig g body c u ->
    Maybe (Tuple2 (b :~: d) (MultAppTree sig g (ECast body co) d u))
recoverFullCast sig g body wf bodyTy sourceCo usageCo child =
    case coUnique sourceCo usageCo of
        CoEndsEq Refl Refl -> case recoverFullMultAppTreeAligned sig g body wf bodyTy child of
            Just (_, tree) -> Just (Refl, MultAppCast usageCo tree)
            Nothing -> Nothing

-- | Align representational cast endpoints by coercion determinacy.
recoverFullCastR ::
    foreach (sig :: Sig) (g :: List Entry) (body :: Expr) ->
    WfCtx sig g ->
    HasType sig g body a ->
    RCoHas sig g rco a b ->
    RCoHas sig g rco c d ->
    TypedUsageOk sig g body c u ->
    Maybe (Tuple2 (b :~: d) (MultAppTree sig g (ECastR body rco) d u))
recoverFullCastR sig g body wf bodyTy sourceRCo usageRCo child =
    case rcoUnique sourceRCo usageRCo of
        CoEndsEq Refl Refl -> case recoverFullMultAppTreeAligned sig g body wf bodyTy child of
            Just (_, tree) -> Just (Refl, MultAppCastR usageRCo tree)
            Nothing -> Nothing

-- | Recover constructor slots across all six slot kinds using full tree recovery.
recoverMultSlotsFull ::
    foreach (sig :: Sig) (g :: List Entry) (slots :: List Slot) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) (env :: List Arg) ->
    WfCtx sig g ->
    SlotsOk sig g slots xs kos es env ->
    TypedSlotsUsageOk sig g slots xs kos es env d ->
    Maybe (MultSlots sig g slots xs kos es env d)
recoverMultSlotsFull _ _ [] [] [] [] _ _ SlotsNil (TSUNil isG) = Just (MultSlotsNil isG)
recoverMultSlotsFull sig g (SEx _ : slots) (x : xs) kos es env wf (SlotsEx _ restTy) (TSUEx restUse) =
    case recoverMultSlotsFull sig g slots xs kos es (ArgTy x : env) wf restTy restUse of
        Just rest -> Just (MultSlotsEx rest)
        Nothing -> Nothing
recoverMultSlotsFull sig g (SEq _ _ _ : slots) xs (RANom co : kos) es env wf (SlotsEq _ restTy) (TSUEq restUse) =
    case recoverMultSlotsFull sig g slots xs kos es (ArgCo co : env) wf restTy restUse of
        Just rest -> Just (MultSlotsEq rest)
        Nothing -> Nothing
recoverMultSlotsFull sig g (SEqR _ : slots) xs (RARep _ : kos) es env wf (SlotsEqR _ restTy) (TSUEqR restUse) =
    case recoverMultSlotsFull sig g slots xs kos es env wf restTy restUse of
        Just rest -> Just (MultSlotsEqR rest)
        Nothing -> Nothing
recoverMultSlotsFull sig g (SSizeOrd _ _ _ _ : slots) xs (RASizeOrd _ : kos) es env wf (SlotsSizeOrd _ restTy) (TSUSizeOrd restUse) =
    case recoverMultSlotsFull sig g slots xs kos es env wf restTy restUse of
        Just rest -> Just (MultSlotsSizeOrd rest)
        Nothing -> Nothing
recoverMultSlotsFull sig g (SPrimField _ : slots) xs kos (e : es) env wf (SlotsPrim eTy restTy) (TSUPrim eUse restUse) =
    case (recoverFullMultAppTreeAligned sig g e wf eTy eUse, recoverMultSlotsFull sig g slots xs kos es env wf restTy restUse) of
        (Just (Refl, eTree), Just rest) -> Just (MultSlotsPrim eTree rest)
        _ -> Nothing
recoverMultSlotsFull sig g (SField mp _ : slots) xs kos (e : es) env wf (SlotsField _ eTy restTy) (TSUField (Is grade) parsed eUse restUse) =
    case ( checkScopedMult (lenCtx g) (substParamsD Zero env mp) parsed
         , recoverFullMultAppTreeAligned sig g e wf eTy eUse
         , recoverMultSlotsFull sig g slots xs kos es (ArgTy (reflect e) : env) wf restTy restUse
         ) of
        (Just scope, Just (Refl, eTree), Just rest) -> Just (MultSlotsField grade scope parsed eTree rest)
        _ -> Nothing
recoverMultSlotsFull _ _ [] (_ : _) _ _ _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ [] [] (_ : _) _ _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ [] [] [] (_ : _) _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ (SEx _ : _) [] _ _ _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ (SEq _ _ _ : _) _ [] _ _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ (SEqR _ : _) _ [] _ _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ (SSizeOrd _ _ _ _ : _) _ [] _ _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ (SPrimField _ : _) _ _ [] _ _ ok _ = case ok of {}
recoverMultSlotsFull _ _ (SField _ _ : _) _ _ [] _ _ ok _ = case ok of {}

-- | Recover literal case arms using full tree recovery.
recoverMultLitArmsFull ::
    foreach (sig :: Sig) (g :: List Entry) (p :: PrimTy) (arms :: List Expr) (def :: Expr) ->
    WfCtx sig (ETerm (TPrim p) : g) ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    TypedLitAltsUsageOk sig g p q ks arms def r d ->
    Maybe (MultLitArms sig g p q ks arms def r d)
recoverMultLitArmsFull sig g p [] def wf LBNil defTy (TLUNil defUse headBound) =
    case recoverFullMultAppTree sig (ETerm (TPrim p) : g) def wf defTy defUse of
        Just tree -> Just (MultLitDefault tree headBound)
        Nothing -> Nothing
recoverMultLitArmsFull sig g p (arm : arms) def wf (LBCons armTy armsTy) defTy (TLUCons armUse headBound armsUse) =
    case ( recoverFullMultAppTree sig (ETerm (TPrim p) : g) arm wf armTy armUse
         , recoverMultLitArmsFull sig g p arms def wf armsTy defTy armsUse
         ) of
        (Just tree, Just rest) -> Just (MultLitArm tree headBound rest)
        _ -> Nothing

-- | Recover ordinary case arms across all six constructor slot kinds.
recoverMultOrdArms ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) ->
    WfCtx sig g ->
    AltsOk sig g q alts cs ts hrT r ->
    TypedAltsUsageOk sig g q alts cs ts hrU r d ->
    Maybe (MultOrdArms sig g q alts cs ts hrT r d)
recoverMultOrdArms _ _ _ [] [] _ _ AltsNil (TAUEmpty bf len) = Just (MultOrdEmpty bf len)
recoverMultOrdArms sig g _ [alt] [MkCon _] _ wf (AltsCons grades1 altTy AltsNil) (TAUOne _ altUse) =
    case recoverFullMultAppTreeAligned sig g alt wf altTy altUse of
        Just (Refl, altTree) -> Just (MultOrdOne grades1 altTree)
        Nothing -> Nothing
recoverMultOrdArms sig g q (alt : a2 : alts) (MkCon _ : c2 : cs) ts wf (AltsCons grades1 altTy restTy) (TAUCons _ altUse restUse) =
    case ( recoverFullMultAppTreeAligned sig g alt wf altTy altUse
         , recoverMultOrdArms sig g q (a2 : alts) (c2 : cs) ts wf restTy restUse
         ) of
        (Just (Refl, altTree), Just rest) -> Just (MultOrdCons grades1 altTree rest)
        _ -> Nothing
recoverMultOrdArms _ _ _ [] (_ : _) _ _ altsOk _ = case altsOk of {}
recoverMultOrdArms _ _ _ (_ : _) [] _ _ altsOk _ = case altsOk of {}

-- | Recover retained case arms across constructor telescopes.
recoverMultRetainedArms ::
    foreach (sig :: Sig) (g :: List Entry) (q :: Ty) (alts :: List Expr) (cs :: List Con) (ts :: List Ty) (idx :: Ty) (d :: Nat) (j :: Nat) ->
    WfCtx sig g ->
    AltsROk sig g q alts cs ts idx d j r ->
    TypedAltsRUsageOk sig g q alts cs ts idx d j r da ->
    Maybe (MultRetainedArms sig g q alts cs ts idx d j r da)
recoverMultRetainedArms _ _ _ [] [] _ _ _ _ _ AltsRNil (TARUEmpty bf len) = Just (MultRetainedEmpty bf len)
recoverMultRetainedArms sig g _ [alt] [MkCon _] _ _ _ _ wf (AltsRCons _ _ altTy AltsRNil) (TARUOne fields2 grades2 altUse) =
    case recoverFullMultAppTreeAligned sig g alt wf altTy altUse of
        Just (_, altTree) -> Just (MultRetainedOne fields2 grades2 altTree)
        Nothing -> Nothing
recoverMultRetainedArms sig g q (alt : a2 : alts) (MkCon _ : c2 : cs) ts idx d j wf (AltsRCons _ _ altTy restTy) (TARUCons fields2 grades2 altUse restUse) =
    case ( recoverFullMultAppTreeAligned sig g alt wf altTy altUse
         , recoverMultRetainedArms sig g q (a2 : alts) (c2 : cs) ts idx d (Succ j) wf restTy restUse
         ) of
        (Just (_, altTree), Just rest) -> Just (MultRetainedCons fields2 grades2 altTree rest)
        _ -> Nothing
recoverMultRetainedArms sig g _ [alt] [MkCon _] _ _ _ _ wf (AltsRConsGadt _ _ altTy AltsRNil) (TARUOneGadt grs2 grades2 altUse) =
    case recoverFullMultAppTreeAligned sig g alt wf altTy altUse of
        Just (_, altTree) -> Just (MultRetainedOneGadt grs2 grades2 altTree)
        Nothing -> Nothing
recoverMultRetainedArms sig g q (alt : a2 : alts) (MkCon _ : c2 : cs) ts idx d j wf (AltsRConsGadt _ _ altTy restTy) (TARUConsGadt grs2 grades2 altUse restUse) =
    case ( recoverFullMultAppTreeAligned sig g alt wf altTy altUse
         , recoverMultRetainedArms sig g q (a2 : alts) (c2 : cs) ts idx d (Succ j) wf restTy restUse
         ) of
        (Just (_, altTree), Just rest) -> Just (MultRetainedConsGadt grs2 grades2 altTree rest)
        _ -> Nothing
recoverMultRetainedArms _ _ _ [_] [MkCon _] _ _ _ _ _ (AltsRCons fo _ _ AltsRNil) (TARUOneGadt grs _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
recoverMultRetainedArms _ _ _ (_ : _ : _) (MkCon _ : _ : _) _ _ _ _ _ (AltsRCons fo _ _ _) (TARUConsGadt grs _ _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
recoverMultRetainedArms _ _ _ [_] [MkCon _] _ _ _ _ _ (AltsRConsGadt grs _ _ AltsRNil) (TARUOne fo _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
recoverMultRetainedArms _ _ _ (_ : _ : _) (MkCon _ : _ : _) _ _ _ _ _ (AltsRConsGadt grs _ _ _) (TARUCons fo _ _ _) =
    case fieldsOfDisjointNonVanilla fo grs of {}
recoverMultRetainedArms _ _ _ [] (_ : _) _ _ _ _ _ altsOk _ = case altsOk of {}
recoverMultRetainedArms _ _ _ (_ : _) [] _ _ _ _ _ altsOk _ = case altsOk of {}

{- | Recover a 'MultAppTree' and align types across all 27 constructors,
including 'ECase' and 'ECaseR'.
-}
recoverFullMultAppTreeAligned ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TypedUsageOk sig g e b d ->
    Maybe (Tuple2 (a :~: b) (MultAppTree sig g e b d))
recoverFullMultAppTreeAligned sig g e wf typing use = case e of
    EVar x -> case (typing, use) of
        (TyVar expected, TUOVar _ _ actual) -> case lookupEntryUnique expected actual of
            Refl -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar x)) use)
        (TyVarR expected, TUOVarR _ _ actual) -> case lookupEntryUnique expected actual of
            Refl -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar x)) use)
        (TyVarTR expected, TUOVarTR _ _ actual) -> case lookupEntryUnique expected actual of
            Refl -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchVar x)) use)
        _ -> Nothing
    EMatch _ -> case (typing, use) of
        (TyMatch, TUOMatch isG) -> Just (Refl, MultAppMatch isG)
    EMultOne -> case (typing, use) of
        (TyMultOne, TUOMultOne isG) -> Just (Refl, MultAppMultOne isG)
    EMultMany -> case (typing, use) of
        (TyMultMany, TUOMultMany isG) -> Just (Refl, MultAppMultMany isG)
    EMultMul p q -> case (typing, use) of
        (TyMultMul pTy qTy, TUOMultMul pUse qUse) ->
            case (recoverFullMultAppTree sig g p wf pTy pUse, recoverFullMultAppTree sig g q wf qTy qUse) of
                (Just pTree, Just qTree) -> Just (Refl, MultAppMultMul pTree qTree)
                _ -> Nothing
    ELit _ -> case (typing, use) of
        (TyLit, TUOLit _) -> Just (Refl, MultAppLeaf (ErasedBetaBase LitBranchValue) use)
    EIntAdd _ f x -> case (typing, use) of
        (TyIntAdd fTy xTy, TUOIntAdd fUse xUse) ->
            case (litBranchForm f, litBranchForm x) of
                (Just lf, Just lx) -> Just (Refl, MultAppLeaf (ErasedBetaBase (LitBranchAdd lf lx)) use)
                _ -> case (recoverFullMultAppTree sig g f wf fTy fUse, recoverFullMultAppTree sig g x wf xTy xUse) of
                    (Just fTree, Just xTree) -> Just (Refl, MultAppIntAdd fTree xTree)
                    _ -> Nothing
    ETApp f _ -> case (typing, use) of
        (TyTApp fnTy _, TUOTApp fnUse) -> case recoverFullMultAppTreeAligned sig g f wf fnTy fnUse of
            Just (Refl, fn) -> case typeOfD sig g f fnTy of
                Is (TAll _ _ _ b) -> Just (Refl, MultAppType b fn)
            Nothing -> Nothing
    ECoApp f _ -> case (typing, use) of
        (TyCoApp fnTy _, TUOCoApp fnUse) -> case recoverFullMultAppTreeAligned sig g f wf fnTy fnUse of
            Just (Refl, fn) -> case typeOfD sig g f fnTy of
                Is (TCoArr _ _ _ _ b) -> Just (Refl, MultAppCo b fn)
            Nothing -> Nothing
    ECoAppR f _ -> case (typing, use) of
        (TyCoAppR fnTy _, TUOCoAppR fnUse) -> case recoverFullMultAppTreeAligned sig g f wf fnTy fnUse of
            Just (Refl, fn) -> case typeOfD sig g f fnTy of
                Is (TCoArrR _ _ b) -> Just (Refl, MultAppRep b fn)
            Nothing -> Nothing
    ESizeOrdApp f _ -> case (typing, use) of
        (TySizeOrdApp fnTy _, TUOSizeOrdApp fnUse) -> case recoverFullMultAppTreeAligned sig g f wf fnTy fnUse of
            Just (Refl, fn) -> Just (Refl, MultAppOrder fn)
            Nothing -> Nothing
    EApp f x -> case (typing, use) of
        (TyApp fnTy argTy, TUOApp (Is grade) parsed fnUse argUse) ->
            case (recoverFullMultAppTreeAligned sig g f wf fnTy fnUse, recoverFullMultAppTreeAligned sig g x wf argTy argUse) of
                (Just (Refl, fn), Just (Refl, arg)) ->
                    case typeOfD sig g f fnTy of
                        Is (TArr _ _ p _ _ _ _) -> case tyTypeScopedU sig g f wf fnTy of
                            SUNode (SUsCons _ (SUsCons _ (SUsCons (SUNom scope) _))) ->
                                Just (Refl, MultAppNode p grade scope parsed fn arg)
                _ -> Nothing
        (TyAppR fnTy argTy, TUOAppR (Is grade) parsed fnUse argUse) ->
            case (recoverFullMultAppTreeAligned sig g f wf fnTy fnUse, recoverFullMultAppTreeAligned sig g x wf argTy argUse) of
                (Just (Refl, fn), Just (Refl, arg)) ->
                    case typeOfD sig g f fnTy of
                        Is (TPi _ _ p _ b) -> case tyTypeScopedU sig g f wf fnTy of
                            SUNode (SUsCons _ (SUsCons _ (SUsCons (SUNom scope) _))) ->
                                Just (Refl, MultAppRetained p grade b scope parsed fn arg)
                _ -> Nothing
        _ -> Nothing
    ELam _ p dom body -> case (typing, use) of
        (TyLam kp _ ka bodyTy _ (RuntimeType _ kb), TUOLam (Is grade) parsed (Is h2) bodyUse headBound) ->
            case kindOfD sig g dom ka of
                Is (KTy KClassSort h1) -> case eqTy h1 (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) of
                    Just Refl -> case recoverFullMultAppTreeAligned sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
                        Just (Refl, tree) -> case typeOfD sig (ETerm dom : g) body bodyTy of
                            Is r -> case kindOfD sig g (lowerTy r) kb of
                                Is (KTy KClassSort h2') -> case eqTy h2' h2 of
                                    Just Refl -> Just (Refl, MultAppLam p grade h2 dom r kp parsed tree headBound)
                                    Nothing -> Nothing
                        Nothing -> Nothing
                    Nothing -> Nothing
    ELamR _ _ p dom body -> case (typing, use) of
        (TyLamR kp ka _ bodyTy, TUOLamR (Is grade) parsed bodyUse headBound) ->
            case recoverFullMultAppTreeAligned sig (ERet dom : g) body (ExtendCtx (RetEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
                Just (Refl, tree) -> case typeOfD sig (ERet dom : g) body bodyTy of
                    Is r -> Just (Refl, MultAppLamR p grade dom r kp parsed tree headBound)
                Nothing -> Nothing
    ETLam _ k body -> case (typing, use) of
        (TyTLam wk _ bodyTy, TUOTLam bodyUse headBound) ->
            case recoverFullMultAppTreeAligned sig (EType k : g) body (ExtendCtx (TypeEntry wk) wf) bodyTy bodyUse of
                Just (Refl, tree) -> Just (Refl, MultAppTLam tree headBound)
                Nothing -> Nothing
    ECoLam l r body -> case (typing, use) of
        (TyCoLam _ _ kl kr _ bodyTy, TUOCoLam (Is k1') (Is k2') bodyUse headBound) ->
            case (kindOfD sig g l kl, kindOfD sig g r kr) of
                (Is k1, Is k2) -> case (eqKind k1 k1', eqKind k2 k2') of
                    (Just Refl, Just Refl) ->
                        case recoverFullMultAppTreeAligned sig (ECoer l r : g) body (ExtendCtx (NomEntry kl kr) wf) bodyTy bodyUse of
                            Just (Refl, tree) -> Just (Refl, MultAppCoLam (Is k1) (Is k2) tree headBound)
                            Nothing -> Nothing
                    _ -> Nothing
    ECoLamR l r body -> case (typing, use) of
        (TyCoLamR kl kr _ bodyTy, TUOCoLamR bodyUse headBound) ->
            case recoverFullMultAppTreeAligned sig (ECoerR l r : g) body (ExtendCtx (RepEntry (liftedResult kl) (liftedResult kr)) wf) bodyTy bodyUse of
                Just (Refl, tree) -> Just (Refl, MultAppRepLam tree headBound)
                Nothing -> Nothing
    ECaseMatch scrut _ matched unmatched -> case (typing, use) of
        (TyCaseMatch scrutTy _ yesTy noTy, TUOCaseMatch (Is grade) scrutUse yesUse noUse) ->
            case ( recoverFullMultAppTree sig g scrut wf scrutTy scrutUse
                 , recoverFullMultAppTree sig g matched wf yesTy yesUse
                 , recoverFullMultAppTree sig g unmatched wf noTy noUse
                 ) of
                (Just scrutTree, Just yesTree, Just noTree) ->
                    Just (Refl, MultAppMatchCase grade scrutTree yesTree noTree)
                _ -> Nothing
    ECaseLit scrut _ _ arms def -> case (typing, use) of
        (TyCaseLit scrutTy _ _ armsTy defTy, TUOCaseLit (Is grade) scrutUse armsUse) ->
            case recoverFullMultAppTreeAligned sig g scrut wf scrutTy scrutUse of
                Just (Refl, scrutTree) -> case typeOfD sig g scrut scrutTy of
                    Is (TPrim p) ->
                        case recoverMultLitArmsFull sig g p arms def (ExtendCtx (TermEntry (SomeRuntimeType (primitiveResult p))) wf) armsTy defTy armsUse of
                            Just armsTree -> Just (Refl, MultAppLitCase p grade scrutTree armsTree)
                            Nothing -> Nothing
                Nothing -> Nothing
    ECase _ _ _ _ -> case (typing, use) of
        (TyCase _ _ _ _ _ _, TUOCase _ _ _ _ _) ->
            case (sameLenR (typedUsageLen use), checkMultAppTree sig g e typing) of
                (Is dUse, Just (CheckedMultAppTree delta tree)) ->
                    case eqUsageCtx delta dUse of
                        Just Refl -> Just (Refl, tree)
                        Nothing -> Nothing
                _ -> Nothing
    ECaseR _ _ _ _ _ _ -> case (typing, use) of
        (TyCaseR _ _ _ _ _ _ _ _, TUOCaseR _ _ _ _ _) ->
            case (sameLenR (typedUsageLen use), checkMultAppTree sig g e typing) of
                (Is dUse, Just (CheckedMultAppTree delta tree)) ->
                    case eqUsageCtx delta dUse of
                        Just Refl -> Just (Refl, tree)
                        Nothing -> Nothing
                _ -> Nothing
    ELet p dom rhs body -> case (typing, use) of
        (TyLet kp ka rhsTy bodyTy _ index, TUOLet (Is grade) parsed rhsUse bodyUse headBound _) ->
            case ( recoverFullMultAppTree sig g rhs wf rhsTy rhsUse
                 , recoverFullMultAppTreeAligned sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse
                 ) of
                (Just rhsTree, Just (Refl, bodyTree)) -> case typeOfD sig (ETerm dom : g) body bodyTy of
                    Is r -> Just (Refl, MultAppLet p grade dom r kp parsed rhsTree bodyTree headBound index)
                _ -> Nothing
    ECon _ _ ts _ xs kos es -> case (typing, use) of
        (TyCon decl1 ctor1 _ slotsTy, TUOCon decl2 ctor2 slotsUse) ->
            case lookupAlgUnique decl1 decl2 of
                AlgEq Refl Refl -> case lookupUnique ctor1 ctor2 of
                    Refl -> case algConsVal sig decl1 of
                        Is cs -> case lookupVal cs ctor1 of
                            Is (MkCon slots) ->
                                case recoverMultSlotsFull sig g slots xs kos es (tyArgs (revTys ts)) wf slotsTy slotsUse of
                                    Just slotsTree -> Just (Refl, MultAppCon decl1 ctor1 slotsTree)
                                    Nothing -> Nothing
    ESolo field -> case (typing, use) of
        (TySolo _ fieldTy, TUOSolo fieldUse) ->
            case recoverFullMultAppTreeAligned sig g field wf fieldTy fieldUse of
                Just (Refl, fieldTree) -> Just (Refl, MultAppSolo fieldTree)
                Nothing -> Nothing
    ECaseSolo producer arm -> case (typing, use) of
        (TyCaseSolo solo prodTy armTy _, TUOCaseSolo (Is grade) parsed prodUse armUse) ->
            case (recoverFullMultAppTreeAligned sig g producer wf prodTy prodUse, recoverFullMultAppTreeAligned sig g arm wf armTy armUse) of
                (Just (Refl, prodTree), Just (Refl, armTree)) -> case solo of
                    SoloOne -> Just (Refl, MultAppCaseSolo TMultOne grade SoloOne parsed prodTree armTree)
                    SoloMany -> Just (Refl, MultAppCaseSolo TMultMany grade SoloMany parsed prodTree armTree)
                _ -> Nothing
    EFix a body -> case (typing, use) of
        (TyFix ka bodyTy, TUOFix bodyUse) ->
            case recoverFullMultAppTree sig (ETerm a : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
                Just bodyTree -> Just (Refl, MultAppFix a bodyTree)
                Nothing -> Nothing
    EAbsurd _ _ -> case (typing, use) of
        (TyAbsurd _ _ _, TUOAbsurd co apart bf len) -> Just (Refl, MultAppAbsurd co apart bf len)
    ECast body _ -> case use of
        TUOCast co child -> case typing of
            TyCast bodyTy sourceCo _ -> recoverFullCast sig g body wf bodyTy sourceCo co child
    ECastR body _ -> case use of
        TUOCastR rco child -> case typing of
            TyCastR bodyTy sourceRCo _ -> recoverFullCastR sig g body wf bodyTy sourceRCo rco child
    ESubMult e0 _ -> case (typing, use) of
        (TySubMult innerTy sourceCo, TUOSubMult usageCo innerUse) ->
            case subMultUnique sourceCo usageCo of
                CoEndsEq Refl Refl -> case recoverFullMultAppTreeAligned sig g e0 wf innerTy innerUse of
                    Just (_, tree) -> Just (Refl, MultAppSubMult usageCo tree)
                    Nothing -> Nothing
    _ -> Nothing

-- | Structural fallback for 'recoverFullMultAppTree' when usage differs from 'checkMultAppTree'.
recoverFullMultAppTreeStruct ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TypedUsageOk sig g e a d ->
    Maybe (MultAppTree sig g e a d)
recoverFullMultAppTreeStruct sig g (ESizeOrdLam p body) wf (TySizeOrdLam predForm kp (Is r) _ bodyTy) (TUOSizeOrdLam bodyUse headBound) =
    case recoverFullMultAppTree sig (ESizeOrd p : g) body (ExtendCtx (SizeOrdEntry predForm kp) wf) bodyTy bodyUse of
        Just tree -> Just (MultAppOrderLam r tree headBound)
        Nothing -> Nothing
recoverFullMultAppTreeStruct sig g e wf typing use =
    case recoverFullMultAppTreeAligned sig g e wf typing use of
        Just (Refl, tree) -> Just tree
        Nothing -> Nothing

{- | Recover a full 'MultAppTree' across all 27 constructors (including
'ECase', 'ECaseR', and arbitrarily nested 'ESizeOrdLam') when typing and
usage already agree on the result type.
-}
recoverFullMultAppTree ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TypedUsageOk sig g e a d ->
    Maybe (MultAppTree sig g e a d)
recoverFullMultAppTree sig g e wf typing use =
    case (sameLenR (typedUsageLen use), checkMultAppTree sig g e typing) of
        (Is dUse, Just (CheckedMultAppTree delta tree)) ->
            case eqUsageCtx delta dUse of
                Just Refl -> Just tree
                Nothing -> recoverFullMultAppTreeStruct sig g e wf typing use
        _ -> recoverFullMultAppTreeStruct sig g e wf typing use

{- | Recover a 'MultAppTree' whose usage fits within the budget @d@ of a
'TypedUsageOk' derivation, handling tighter 'EAbsurd' and empty-case budgets.
-}
recoverMultTreeBudget ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    TypedUsageOk sig g e a d ->
    Maybe (RecoveredMultTree sig g e a d)
recoverMultTreeBudget sig g e wf typing use =
    case sameLenR (typedUsageLen use) of
        Is dUse -> case recoverFullMultAppTree sig g e wf typing use of
            Just tree -> Just (RecoveredMultTree tree (subCtxRefl dUse))
            Nothing -> case checkMultAppTree sig g e typing of
                Just (CheckedMultAppTree delta tree) -> case checkSubCtx delta dUse of
                    Just sub -> Just (RecoveredMultTree tree sub)
                    Nothing -> Nothing
                Nothing -> Nothing

-- | Align the result type of 'HasType' and 'NeedEvalUse' across all 27 forms and spent cells.
matchNeedEvalType ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    WfCtx sig g ->
    HasType sig g e a ->
    NeedEvalUse sig g e b d ->
    Maybe (a :~: b)
matchNeedEvalType sig g e wf ty (NEULive u) = case e of
    ECase _ _ _ _ -> case (ty, u) of (TyCase _ _ _ _ _ _, TUOCase _ _ _ _ _) -> Just Refl
    ECaseR _ _ _ _ _ _ -> case (ty, u) of (TyCaseR _ _ _ _ _ _ _ _, TUOCaseR _ _ _ _ _) -> Just Refl
    ECaseMatch _ _ _ _ -> case (ty, u) of (TyCaseMatch _ _ _ _, TUOCaseMatch _ _ _ _) -> Just Refl
    ECaseLit _ _ _ _ _ -> case (ty, u) of (TyCaseLit _ _ _ _ _, TUOCaseLit _ _ _) -> Just Refl
    _ -> case recoverFullMultAppTreeAligned sig g e wf ty u of
        Just (eq, _) -> Just eq
        Nothing -> Nothing
matchNeedEvalType sig g (ELet _ dom _ body) wf (TyLet _ ka _ bodyTy _ _) (NEUSpent _ _ bodyUse) =
    case matchNeedEvalType sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType sig g (ELet _ dom _ body) wf (TyLet _ ka _ bodyTy _ _) (NEULet _ _ _ bodyUse _ _) =
    case matchNeedEvalType sig (ETerm dom : g) body (ExtendCtx (TermEntry (SomeRuntimeType (liftedResult ka))) wf) bodyTy bodyUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType sig g (EApp f _) wf (TyApp fnTy _) (NEUApp _ _ fnUse _) =
    case matchNeedEvalType sig g f wf fnTy fnUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType sig g (EApp f _) wf (TyAppR fnTy _) (NEUAppR _ _ fnUse _) =
    case matchNeedEvalType sig g f wf fnTy fnUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType _ _ (EApp _ _) _ (TyApp _ _) (NEUAppR _ _ _ _) = Nothing
matchNeedEvalType _ _ (EApp _ _) _ (TyAppR _ _) (NEUApp _ _ _ _) = Nothing
matchNeedEvalType sig g (ETApp f _) wf (TyTApp fnTy _) (NEUTApp fnUse) =
    case matchNeedEvalType sig g f wf fnTy fnUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType sig g (ECoApp f _) wf (TyCoApp fnTy _) (NEUCoApp fnUse) =
    case matchNeedEvalType sig g f wf fnTy fnUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType sig g (ECoAppR f _) wf (TyCoAppR fnTy _) (NEUCoAppR fnUse) =
    case matchNeedEvalType sig g f wf fnTy fnUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType sig g (ESizeOrdApp f _) wf (TySizeOrdApp fnTy _) (NEUSizeOrdApp fnUse) =
    case matchNeedEvalType sig g f wf fnTy fnUse of
        Just Refl -> Just Refl
        Nothing -> Nothing
matchNeedEvalType _ _ (ECase _ _ _ _) _ (TyCase _ _ _ _ _ _) (NEUCase _ _ _ _ _ _) = Just Refl
matchNeedEvalType _ _ (ECaseMatch _ _ _ _) _ (TyCaseMatch _ _ _ _) (NEUCaseMatch _ _ _ _) = Just Refl
matchNeedEvalType _ _ (ECaseLit _ _ _ _ _) _ (TyCaseLit _ _ _ _ _) (NEUCaseLit _ _ _) = Just Refl
matchNeedEvalType _ _ (ECaseR _ _ _ _ _ _) _ (TyCaseR _ _ _ _ _ _ _ _) (NEUCaseR _ _ _ _ _) = Just Refl
matchNeedEvalType sig g (ECaseSolo _ arm) wf (TyCaseSolo _ _ armTy _) (NEUCaseSolo _ _ _ armUse) =
    case recoverFullMultAppTreeAligned sig g arm wf armTy armUse of
        Just (Refl, _) -> Just Refl
        Nothing -> Nothing
matchNeedEvalType _ _ (EIntAdd _ _ _) _ (TyIntAdd _ _) (NEUIntAddLeft _ _) = Just Refl
matchNeedEvalType _ _ (EIntAdd _ _ _) _ (TyIntAdd _ _) (NEUIntAddRight _ _) = Just Refl

-- | Equality of datatype constructor heads and argument lists.
type ConAppEq :: Nat -> List Ty -> Nat -> List Ty -> Type
data ConAppEq d1 ts1 d2 ts2 where
    ConAppEq :: ConAppEq d ts d ts

tConSpineAccKArgs ::
    forall sig g f ts ks env acc.
    KArgs sig g ts ks env ->
    tConSpineAcc (applyTyArgs f ts) acc :~: tConSpineAcc f (appendTys ts acc)
tConSpineAccKArgs KArgsNil = Refl
tConSpineAccKArgs (KArgsCons (_ :: HasKind sig g t kt) rest) =
    tConSpineAccKArgs @_ @_ @(TApp f t) @_ @_ @_ @acc rest

appendTysNilKArgs ::
    forall sig g ts ks env.
    KArgs sig g ts ks env ->
    appendTys ts [] :~: ts
appendTysNilKArgs KArgsNil = Refl
appendTysNilKArgs (KArgsCons _ rest) = case appendTysNilKArgs rest of Refl -> Refl

-- | Injectivity of 'tConApp' using a 'KArgs' witness on the right-hand side.
tConAppInjKArgs ::
    forall sig g d1 ts1 d2 ks2 cs2 ts2 env2.
    foreach (d1 :: Nat) (ts1 :: List Ty) ->
    LookupAlg sig d2 ks2 cs2 ->
    KArgs sig g ts2 ks2 env2 ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    ConAppEq d1 ts1 d2 ts2
tConAppInjKArgs d1 ts1 _ ka2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineAccKArgs @_ @_ @(TCon d2) @_ @_ @_ @[] ka2 of
        Refl -> case appendTysNilKArgs ka2 of
            Refl -> case eq of
                Refl -> ConAppEq

-- ---------------------------------------------------------------------------
-- 2. Live Solo let lifting
-- ---------------------------------------------------------------------------

-- | Float a live let out of 'ECaseSolo' producer position with an arbitrary 'MultAppTree' arm.
preserveNeedLiftCaseSoloTree ::
    forall mp rhs prod a q hr da dp.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (arm :: Expr) (r :: Ty) (pm :: Mult) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q pm ->
    HasType sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) ->
    RuntimeType sig g hr r ->
    MultAppTree sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) da ->
    LiveLet sig g mp dom rhs prod (TSolo a) dp ->
    Maybe
        ( LiveNeedStep
            sig
            g
            (ECaseSolo (ELet mp dom rhs prod) arm)
            (ELet (floatedLetGrade q mp) dom rhs (ECaseSolo prod (shiftE Zero arm)))
            r
            (addCtx da (scaleCtx pm dp))
        )
preserveNeedLiftCaseSoloTree sig g dom arm r pm solo grade armTy kr armTree (LiveLet kmp kdom rhsTy prodTy (Is p) gradeLet rhsUse prodUse su index) =
    case weakenMultAppTreeZero sig (ETerm dom) g arm armTree of
        Nothing -> Nothing
        Just armTree' ->
            let armUse = multTreeUsage armTree
                armUse' = multTreeUsage armTree'
                lenA = typedUsageLen armUse
                armTy' = tyWk @(ETerm dom) sig Zero g arm InsZ armTy
                kr' = runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr
             in case (eraseShift Zero arm, liftAppLowerShift r, typedUsageLen prodUse, typedUsageBF prodUse) of
                    (Refl, Refl, SameLenCons _ headUse lenP, BFCCons _ headBF bfP) ->
                        case uAddZeroL (uScale pm headUse) of
                            Refl -> case solo of
                                SoloOne -> case grade of
                                    MOOne -> case liftLetProduct KMultOne kmp MOOne gradeLet of
                                        (gradeKind, gradeProd, Refl) ->
                                            let newIndex = case index of
                                                    LetIndexFresh tu -> LetIndexFresh (TUCaseSolo tu (freshToTypeUnusedE (freshShiftedE Zero arm)))
                                                    LetIndexMany -> LetIndexMany
                                             in Just
                                                    ( LiveNeedStep
                                                        (TyLet gradeKind kdom rhsTy (TyCaseSolo SoloOne prodTy armTy' kr') (freshShiftedTy Zero r) newIndex)
                                                        (TUOLet (Is (mMul MOne p)) gradeProd rhsUse (TUOCaseSolo (Is MOne) MOOne prodUse armUse') (subUsageScaleBF MOne MOne headUse (UMult p) headBF SMRefl su) (letIndexToTermVarOk gradeProd newIndex))
                                                        (liftLetBudget MOne p lenA lenP (typedUsageLen rhsUse) bfP (typedUsageBF rhsUse))
                                                        NLiftApp
                                                    )
                                SoloMany -> case grade of
                                    MOMany -> case liftLetProduct KMultMany kmp MOMany gradeLet of
                                        (gradeKind, MOMany, Refl) ->
                                            Just
                                                ( LiveNeedStep
                                                    (TyLet gradeKind kdom rhsTy (TyCaseSolo SoloMany prodTy armTy' kr') (freshShiftedTy Zero r) LetIndexMany)
                                                    (TUOLet (Is (mMul MMany p)) MOMany rhsUse (TUOCaseSolo (Is MMany) MOMany prodUse armUse') (subUsageScaleBF MMany MMany headUse (UMult p) headBF SMRefl su) (letIndexToTermVarOk MOMany LetIndexMany))
                                                    (liftLetBudget MMany p lenA lenP (typedUsageLen rhsUse) bfP (typedUsageBF rhsUse))
                                                    NLiftApp
                                                )

-- ---------------------------------------------------------------------------
-- 3. Spent One-let administrative lifting under NeedEvalUse
-- ---------------------------------------------------------------------------

-- | Float a spent One let out of ordinary application function position.
preserveNeedLiftSpentApp ::
    forall mode flag appMp h1 h2 argTy df da val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (f :: Expr) (arg :: Expr) (result :: Ty) (p :: Mult) ->
    MultOfTy (lenCtx g) appMp p ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) f rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne f ->
    lowerTy rTy :~: TArr mode flag appMp h1 h2 argTy result ->
    NeedEvalUse sig (ETerm dom : g) f rTy (UZero : df) ->
    HasType sig g arg argTy ->
    MultAppTree sig g arg argTy da ->
    Maybe (NeedEvalStep sig g (EApp (ELet TMultOne dom val f) arg) (ELet TMultOne dom val (EApp f (shiftE Zero arg))) result (addCtx df (scaleCtx p da)))
preserveNeedLiftSpentApp sig g dom f arg result p grade kdom valTy rv fTy fresh (LetIndexFresh fIdx) eqLower fUse argTy argTree =
    case typeOfD sig (ETerm dom : g) f fTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case weakenMultAppTreeZero sig (ETerm dom) g arg argTree of
                        Nothing -> Nothing
                        Just argTree' ->
                            let argUse' = multTreeUsage argTree'
                                argTy' = tyWk @(ETerm dom) sig Zero g arg InsZ argTy
                             in case (eraseShift Zero arg, liftAppLowerShift result, uScaleZeroEq p, needEvalUseLen fUse) of
                                    (Refl, Refl, Refl, SameLenCons _ _ lenF) ->
                                        case sameLenR (addCtxLen lenF (scaleCtxLen p (typedUsageLen (multTreeUsage argTree)))) of
                                            Is budget ->
                                                let target = TyLet KMultOne kdom valTy (TyApp fTy argTy') (freshShiftedTy Zero result) (LetIndexFresh (TUApp fIdx (freshToTypeUnusedE (freshShiftedE Zero arg))))
                                                 in Just (NeedEvalStep target (NEUSpent rv target (NEUApp (Is p) (weakenGrade grade) fUse argUse')) (subCtxRefl budget) NLiftApp)

-- | Float a spent One let out of retained application function position.
preserveNeedLiftSpentAppR ::
    forall mode vis appMp argTy df da val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (f :: Expr) (arg :: Expr) (body :: Ty) (p :: Mult) ->
    MultOfTy (lenCtx g) appMp p ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) f rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne f ->
    lowerTy rTy :~: TPi mode vis appMp argTy body ->
    NeedEvalUse sig (ETerm dom : g) f rTy (UZero : df) ->
    HasType sig g arg argTy ->
    MultAppTree sig g arg argTy da ->
    Maybe (NeedEvalStep sig g (EApp (ELet TMultOne dom val f) arg) (ELet TMultOne dom val (EApp f (shiftE Zero arg))) (instTm body arg) (addCtx df (scaleCtx p da)))
preserveNeedLiftSpentAppR sig g dom f arg body p grade kdom valTy rv fTy fresh (LetIndexFresh fIdx) eqLower fUse argTy argTree =
    case typeOfD sig (ETerm dom : g) f fTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case weakenMultAppTreeZero sig (ETerm dom) g arg argTree of
                        Nothing -> Nothing
                        Just argTree' ->
                            let argUse' = multTreeUsage argTree'
                                argTy' = tyWk @(ETerm dom) sig Zero g arg InsZ argTy
                             in case (eraseShift Zero arg, liftAppLowerShift (instTm body arg), uScaleZeroEq p, shiftTyInstTm Zero body arg, needEvalUseLen fUse) of
                                    (Refl, Refl, Refl, Refl, SameLenCons _ _ lenF) ->
                                        case sameLenR (addCtxLen lenF (scaleCtxLen p (typedUsageLen (multTreeUsage argTree)))) of
                                            Is budget ->
                                                let target = TyLet KMultOne kdom valTy (TyAppR fTy argTy') (freshShiftedTy Zero (instTm body arg)) (LetIndexFresh (TUApp fIdx (freshToTypeUnusedE (freshShiftedE Zero arg))))
                                                 in Just (NeedEvalStep target (NEUSpent rv target (NEUAppR (Is p) (weakenGrade grade) fUse argUse')) (subCtxRefl budget) NLiftApp)

-- | Float a spent One let past type application.
preserveNeedLiftSpentTApp ::
    forall mode flag k df val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (f :: Expr) (b :: Ty) (t :: Ty) ->
    HasKind sig g t k ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) f rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne f ->
    lowerTy rTy :~: TAll mode flag k b ->
    NeedEvalUse sig (ETerm dom : g) f rTy (UZero : df) ->
    NeedEvalStep sig g (ETApp (ELet TMultOne dom val f) t) (ELet TMultOne dom val (ETApp f (shiftTy Zero t))) (instTy b t) df
preserveNeedLiftSpentTApp sig g dom f b t kt kdom valTy rv fTy fresh (LetIndexFresh fIdx) eqLower fUse =
    case typeOfD sig (ETerm dom : g) f fTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case (shiftWitnessInst Zero t b, liftAppLowerShift (instTy b t), needEvalUseLen fUse) of
                        (Refl, Refl, SameLenCons _ _ lenF) ->
                            case sameLenR lenF of
                                Is budget ->
                                    let target = TyLet KMultOne kdom valTy (TyTApp fTy (kindWk @(ETerm dom) sig Zero g t InsZ kt)) (freshShiftedTy Zero (instTy b t)) (LetIndexFresh (TUTApp fIdx (freshShiftedTy Zero t)))
                                     in NeedEvalStep target (NEUSpent rv target (NEUTApp fUse)) (subCtxRefl budget) NLiftUnbox

-- | Float a spent One let past nominal coercion application.
preserveNeedLiftSpentCoApp ::
    forall k1 k2 l r df val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (f :: Expr) (b :: Ty) (co :: Co) ->
    CoHas sig g co l r ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) f rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne f ->
    lowerTy rTy :~: TCoArr k1 k2 l r b ->
    NeedEvalUse sig (ETerm dom : g) f rTy (UZero : df) ->
    NeedEvalStep sig g (ECoApp (ELet TMultOne dom val f) co) (ELet TMultOne dom val (ECoApp f (shiftCo Zero co))) (instCo b co) df
preserveNeedLiftSpentCoApp sig g dom f b co ev kdom valTy rv fTy fresh (LetIndexFresh fIdx) eqLower fUse =
    case typeOfD sig (ETerm dom : g) f fTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case (shiftTyInstCo Zero b co, liftAppLowerShift (instCo b co), needEvalUseLen fUse) of
                        (Refl, Refl, SameLenCons _ _ lenF) ->
                            case sameLenR lenF of
                                Is budget ->
                                    let target = TyLet KMultOne kdom valTy (TyCoApp fTy (coWk @(ETerm dom) sig Zero g co InsZ ev)) (freshShiftedTy Zero (instCo b co)) (LetIndexFresh (TUCoApp fIdx (freshShiftedCo Zero co)))
                                     in NeedEvalStep target (NEUSpent rv target (NEUCoApp fUse)) (subCtxRefl budget) NLiftCoApp

-- | Float a spent One let past representational coercion application.
preserveNeedLiftSpentCoAppR ::
    forall l r df val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (f :: Expr) (b :: Ty) (co :: RCo) ->
    RCoHas sig g co l r ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) f rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne f ->
    lowerTy rTy :~: TCoArrR l r b ->
    NeedEvalUse sig (ETerm dom : g) f rTy (UZero : df) ->
    NeedEvalStep sig g (ECoAppR (ELet TMultOne dom val f) co) (ELet TMultOne dom val (ECoAppR f (shiftRCo Zero co))) (instRCo b co) df
preserveNeedLiftSpentCoAppR sig g dom f b co ev kdom valTy rv fTy fresh (LetIndexFresh fIdx) eqLower fUse =
    case typeOfD sig (ETerm dom : g) f fTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case (shiftTyInstRCo Zero b co, liftAppLowerShift (instRCo b co), needEvalUseLen fUse) of
                        (Refl, Refl, SameLenCons _ _ lenF) ->
                            case sameLenR lenF of
                                Is budget ->
                                    let target = TyLet KMultOne kdom valTy (TyCoAppR fTy (rcoWk @(ETerm dom) sig Zero g co InsZ ev)) (freshShiftedTy Zero (instRCo b co)) (LetIndexFresh (TUCoAppR fIdx (freshShiftedRCo Zero co)))
                                     in NeedEvalStep target (NEUSpent rv target (NEUCoAppR fUse)) (subCtxRefl budget) NLiftCoApp

-- | Float a spent One let past size-order evidence application.
preserveNeedLiftSpentSizeOrdApp ::
    forall p df val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (f :: Expr) (r :: Ty) (ev :: SizeOrdEv) ->
    SizeOrdHas sig g ev p ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) f rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne f ->
    lowerTy rTy :~: TSizeArr p r ->
    NeedEvalUse sig (ETerm dom : g) f rTy (UZero : df) ->
    NeedEvalStep sig g (ESizeOrdApp (ELet TMultOne dom val f) ev) (ELet TMultOne dom val (ESizeOrdApp f (shiftSizeOrd Zero ev))) r df
preserveNeedLiftSpentSizeOrdApp sig g dom f r ev proof kdom valTy rv fTy fresh (LetIndexFresh fIdx) eqLower fUse =
    case typeOfD sig (ETerm dom : g) f fTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case (liftAppLowerShift r, needEvalUseLen fUse) of
                        (Refl, SameLenCons _ _ lenF) ->
                            case sameLenR lenF of
                                Is budget ->
                                    let target = TyLet KMultOne kdom valTy (TySizeOrdApp fTy (sizeOrdWk @(ETerm dom) sig Zero g ev InsZ proof)) (freshShiftedTy Zero r) (LetIndexFresh (TUSizeOrdApp fIdx (freshShiftedSizeOrd Zero ev)))
                                     in NeedEvalStep target (NEUSpent rv target (NEUSizeOrdApp fUse)) (subCtxRefl budget) NLiftCoApp

-- | Float a spent One let out of ordinary case scrutinee position.
preserveNeedLiftSpentCase ::
    forall ks cs hr da ds rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (val :: Expr) (scrut :: Expr) (q :: Ty) (m :: Mult) (d :: Nat) (ts :: List Ty) (r :: Ty) (alts :: List Expr) ->
    HasKind sig g q (KVal TMultiplicity) ->
    MultOfTy (lenCtx g) q m ->
    LookupAlg sig d ks cs ->
    KArgs sig g ts ks [] ->
    RuntimeType sig g hr r ->
    AltsOk sig g q alts cs ts hr r ->
    MultOrdArms sig g q alts cs ts hr r da ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) scrut rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne scrut ->
    lowerTy rTy :~: tConApp d ts ->
    NeedEvalUse sig (ETerm dom : g) scrut rTy (UZero : ds) ->
    Maybe (NeedEvalStep sig g (ECase q (ELet TMultOne dom val scrut) r alts) (ELet TMultOne dom val (ECase (shiftTy Zero q) scrut (shiftTy Zero r) (shiftEs Zero alts))) r (addCtx (scaleCtx m ds) da))
preserveNeedLiftSpentCase sig g dom val scrut q m d ts r alts kq gq alg args kr@(RuntimeType _ kr') arms armTrees kdom valTy rv scrutTy fresh (LetIndexFresh sIdx) eqLower scrutUse =
    case typeOfD sig (ETerm dom : g) scrut scrutTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case sameLenR (typedAltsUsageLen (multOrdArmsUsage armTrees)) of
                        Is da -> case checkShiftUsageCtxId (lenCtx g) da of
                            Nothing -> Nothing
                            Just Refl ->
                                case (liftAppLowerShift r, eraseShiftEs Zero alts, shiftApplyTyArgs Zero (TCon d) ts, uScaleZeroEq m, needEvalUseLen scrutUse, kindOfD sig g r kr') of
                                    (Refl, Refl, Refl, Refl, SameLenCons _ _ lenS, Is (KTy KClassSort hr)) ->
                                        let letExpr = ELet TMultOne dom val scrut
                                            letTy = TyLet KMultOne kdom valTy scrutTy fresh (LetIndexFresh sIdx)
                                         in case tyWk @(ETerm dom) sig Zero g (ECase q letExpr r alts) InsZ (TyCase kq letTy alg args kr arms) of
                                                TyCase kq' knownScrut alg' args' kr' arms' ->
                                                    case tyUnique knownScrut (tyWk @(ETerm dom) sig Zero g letExpr InsZ letTy) of
                                                        Refl -> case tConAppInjKArgs d (shiftTys Zero ts) alg' args' Refl of
                                                            ConAppEq -> case (lookupAlgUnique alg alg', algConsVal sig alg) of
                                                                (AlgEq Refl Refl, Is cs) ->
                                                                    let armUse' = multOrdArmsUsage (weakenMultOrdArms @(ETerm dom) sig Zero g (ETerm dom : g) q cs ts hr r alts InsZ armTrees)
                                                                        target =
                                                                            TyLet
                                                                                KMultOne
                                                                                kdom
                                                                                valTy
                                                                                (TyCase kq' scrutTy alg' args' kr' arms')
                                                                                (freshShiftedTy Zero r)
                                                                                (LetIndexFresh (TUCase (freshShiftedTy Zero q) sIdx (freshShiftedTy Zero r) (freshToTypeUnusedEs (freshShiftedEs Zero alts))))
                                                                     in case (uAddZeroR UZero, sameLenR (addCtxLen (scaleCtxLen m lenS) (typedAltsUsageLen (multOrdArmsUsage armTrees)))) of
                                                                            (Refl, Is budget) ->
                                                                                Just (NeedEvalStep target (NEUSpent rv target (NEUCase (Is m) (weakenGrade gq) alg' args' scrutUse armUse')) (subCtxRefl budget) NLiftCase)

-- | Float a spent One let out of matchability case scrutinee position.
preserveNeedLiftSpentCaseMatch ::
    forall hr dy dn ds val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (scrut :: Expr) (r :: Ty) (yes :: Expr) (no :: Expr) (m :: Mult) ->
    RuntimeType sig g hr r ->
    HasType sig g yes r ->
    HasType sig g no r ->
    MultAppTree sig g yes r dy ->
    MultAppTree sig g no r dn ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) scrut rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne scrut ->
    lowerTy rTy :~: TMatchability ->
    NeedEvalUse sig (ETerm dom : g) scrut rTy (UZero : ds) ->
    Maybe (NeedEvalStep sig g (ECaseMatch (ELet TMultOne dom val scrut) r yes no) (ELet TMultOne dom val (ECaseMatch scrut (shiftTy Zero r) (shiftE Zero yes) (shiftE Zero no))) r (addCtx (scaleCtx m ds) (supCtx dy dn)))
preserveNeedLiftSpentCaseMatch sig g dom scrut r yes no m kr yesTy noTy yesTree noTree kdom valTy rv scrutTy fresh (LetIndexFresh sIdx) eqLower scrutUse =
    case typeOfD sig (ETerm dom : g) scrut scrutTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case (weakenMultAppTreeZero sig (ETerm dom) g yes yesTree, weakenMultAppTreeZero sig (ETerm dom) g no noTree) of
                        (Just yesTree', Just noTree') ->
                            case (liftAppLowerShift r, eraseShift Zero yes, eraseShift Zero no, uScaleZeroEq m, needEvalUseLen scrutUse) of
                                (Refl, Refl, Refl, Refl, SameLenCons _ _ lenS) ->
                                    let yesUse' = multTreeUsage yesTree'
                                        noUse' = multTreeUsage noTree'
                                        target =
                                            TyLet
                                                KMultOne
                                                kdom
                                                valTy
                                                (TyCaseMatch scrutTy (runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr) (tyWk @(ETerm dom) sig Zero g yes InsZ yesTy) (tyWk @(ETerm dom) sig Zero g no InsZ noTy))
                                                (freshShiftedTy Zero r)
                                                (LetIndexFresh (TUCaseMatch sIdx (freshShiftedTy Zero r) (freshToTypeUnusedE (freshShiftedE Zero yes)) (freshToTypeUnusedE (freshShiftedE Zero no))))
                                     in case sameLenR (addCtxLen (scaleCtxLen m lenS) (supCtxLen (typedUsageLen (multTreeUsage yesTree)) (typedUsageLen (multTreeUsage noTree)))) of
                                            Is budget ->
                                                Just (NeedEvalStep target (NEUSpent rv target (NEUCaseMatch (Is m) scrutUse yesUse' noUse')) (subCtxRefl budget) NLiftCase)
                        _ -> Nothing

-- | Float a spent One let out of literal case scrutinee position.
preserveNeedLiftSpentCaseLit ::
    forall ks hr da ds val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (scrut :: Expr) (p :: PrimTy) (r :: Ty) (arms :: List Expr) (def :: Expr) (m :: Mult) ->
    RuntimeType sig g hr r ->
    validKeys p ks :~: True ->
    LitBranches sig (ETerm (TPrim p) : g) ks arms (shiftTy Zero r) ->
    HasType sig (ETerm (TPrim p) : g) def (shiftTy Zero r) ->
    MultLitArms sig g p m ks arms def r da ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) scrut rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne scrut ->
    lowerTy rTy :~: TPrim p ->
    NeedEvalUse sig (ETerm dom : g) scrut rTy (UZero : ds) ->
    Maybe (NeedEvalStep sig g (ECaseLit (ELet TMultOne dom val scrut) r ks arms def) (ELet TMultOne dom val (ECaseLit scrut (shiftTy Zero r) ks (shiftEs (Succ Zero) arms) (shiftE (Succ Zero) def))) r (addCtx (scaleCtx m ds) da))
preserveNeedLiftSpentCaseLit sig g dom scrut p r arms def m kr valid branches defTy armTrees kdom valTy rv scrutTy fresh (LetIndexFresh sIdx) eqLower scrutUse =
    case typeOfD sig (ETerm dom : g) scrut scrutTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case sameLenR (typedLitAltsUsageLen (multLitArmsUsage armTrees)) of
                        Is da -> case (eqUsage (shiftUsage (lenCtx g) (UMult m)) (UMult m), checkShiftUsageCtxId (lenCtx g) da) of
                            (Just Refl, Just Refl) ->
                                case (liftAppLowerShift r, eraseShiftEs (Succ Zero) arms, eraseShift (Succ Zero) def, uScaleZeroEq m, needEvalUseLen scrutUse, shiftShiftTy @Zero @Zero LEZero r) of
                                    (Refl, Refl, Refl, Refl, SameLenCons _ _ lenS, Refl) ->
                                        let branches' = wkLitBranches sig g dom p r arms branches
                                            def' = tyWk @(ETerm dom) sig (Succ Zero) (ETerm (TPrim p) : g) def (InsS InsZ) defTy
                                            armUse' = multLitArmsUsage (weakenMultLitArms @(ETerm dom) sig Zero g (ETerm dom : g) p r arms def InsZ armTrees)
                                            target =
                                                TyLet
                                                    KMultOne
                                                    kdom
                                                    valTy
                                                    (TyCaseLit scrutTy (runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr) valid branches' def')
                                                    (freshShiftedTy Zero r)
                                                    (LetIndexFresh (TUCaseLit sIdx (freshShiftedTy Zero r) (freshToTypeUnusedEs (freshShiftedEs (Succ Zero) arms)) (freshToTypeUnusedE (freshShiftedE (Succ Zero) def))))
                                         in case sameLenR (addCtxLen (scaleCtxLen m lenS) (typedLitAltsUsageLen (multLitArmsUsage armTrees))) of
                                                Is budget ->
                                                    Just (NeedEvalStep target (NEUSpent rv target (NEUCaseLit (Is m) scrutUse armUse')) (subCtxRefl budget) NLiftCaseLit)
                            _ -> Nothing
  where
    wkLitBranches ::
        forall ks0.
        foreach (sig0 :: Sig) (g0 :: List Entry) (dom0 :: Ty) (p0 :: PrimTy) (r0 :: Ty) (arms0 :: List Expr) ->
        LitBranches sig0 (ETerm (TPrim p0) : g0) ks0 arms0 (shiftTy Zero r0) ->
        LitBranches sig0 (ETerm (TPrim p0) : ETerm dom0 : g0) ks0 (shiftEs (Succ Zero) arms0) (shiftTy Zero (shiftTy Zero r0))
    wkLitBranches _ _ _ _ _ [] LBNil = LBNil
    wkLitBranches sig0 g0 dom0 p0 r0 (arm0 : arms0) (LBCons armTy rest) =
        case shiftShiftTy @Zero @Zero LEZero r0 of
            Refl ->
                LBCons
                    (tyWk @(ETerm dom0) sig0 (Succ Zero) (ETerm (TPrim p0) : g0) arm0 (InsS InsZ) armTy)
                    (wkLitBranches sig0 g0 dom0 p0 r0 arms0 rest)

-- | Float a spent One let out of 'ECaseSolo' producer position.
preserveNeedLiftSpentCaseSolo ::
    forall a q hr da dp val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (prod :: Expr) (arm :: Expr) (r :: Ty) (pm :: Mult) ->
    SoloArmMult q ->
    MultOfTy (lenCtx g) q pm ->
    HasType sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) ->
    RuntimeType sig g hr r ->
    MultAppTree sig g arm (TArr ModeP unmatchableTy q TypeHeadLifted hr a r) da ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) prod rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne prod ->
    lowerTy rTy :~: TSolo a ->
    NeedEvalUse sig (ETerm dom : g) prod rTy (UZero : dp) ->
    Maybe (NeedEvalStep sig g (ECaseSolo (ELet TMultOne dom val prod) arm) (ELet TMultOne dom val (ECaseSolo prod (shiftE Zero arm))) r (addCtx da (scaleCtx pm dp)))
preserveNeedLiftSpentCaseSolo sig g dom prod arm r pm solo grade armTy kr armTree kdom valTy rv prodTy fresh (LetIndexFresh pIdx) eqLower prodUse =
    case typeOfD sig (ETerm dom : g) prod prodTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case weakenMultAppTreeZero sig (ETerm dom) g arm armTree of
                        Nothing -> Nothing
                        Just armTree' ->
                            let armUse' = multTreeUsage armTree'
                                armTy' = tyWk @(ETerm dom) sig Zero g arm InsZ armTy
                                kr' = runtimeWk sig Zero g r (InsZ @(ETerm dom)) kr
                             in case (eraseShift Zero arm, liftAppLowerShift r, needEvalUseLen prodUse) of
                                    (Refl, Refl, SameLenCons _ _ lenP) ->
                                        case solo of
                                            SoloOne -> case grade of
                                                MOOne ->
                                                    case sameLenR (addCtxLen (typedUsageLen (multTreeUsage armTree)) (scaleCtxLen MOne lenP)) of
                                                        Is budget ->
                                                            let target = TyLet KMultOne kdom valTy (TyCaseSolo SoloOne prodTy armTy' kr') (freshShiftedTy Zero r) (LetIndexFresh (TUCaseSolo pIdx (freshToTypeUnusedE (freshShiftedE Zero arm))))
                                                             in Just (NeedEvalStep target (NEUSpent rv target (NEUCaseSolo (Is MOne) MOOne prodUse armUse')) (subCtxRefl budget) NLiftApp)
                                            SoloMany -> case grade of
                                                MOMany ->
                                                    case sameLenR (addCtxLen (typedUsageLen (multTreeUsage armTree)) (scaleCtxLen MMany lenP)) of
                                                        Is budget ->
                                                            let target = TyLet KMultOne kdom valTy (TyCaseSolo SoloMany prodTy armTy' kr') (freshShiftedTy Zero r) (LetIndexFresh (TUCaseSolo pIdx (freshToTypeUnusedE (freshShiftedE Zero arm))))
                                                             in Just (NeedEvalStep target (NEUSpent rv target (NEUCaseSolo (Is MMany) MOMany prodUse armUse')) (subCtxRefl budget) NLiftApp)

-- | Float a spent One let out of the left operand of 'EIntAdd'.
preserveNeedLiftSpentIntAddLeft ::
    forall w da db val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (a :: Expr) (b :: Expr) ->
    HasType sig g b (TPrim PInt) ->
    MultAppTree sig g b (TPrim PInt) db ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) a rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne a ->
    lowerTy rTy :~: TPrim PInt ->
    NeedEvalUse sig (ETerm dom : g) a rTy (UZero : da) ->
    Maybe (NeedEvalStep sig g (EIntAdd w (ELet TMultOne dom val a) b) (ELet TMultOne dom val (EIntAdd w a (shiftE Zero b))) (TPrim PInt) (addCtx (scaleCtx MMany da) (scaleCtx MMany db)))
preserveNeedLiftSpentIntAddLeft sig g dom a b bTy bTree kdom valTy rv aTy fresh (LetIndexFresh aIdx) eqLower aUse =
    case typeOfD sig (ETerm dom : g) a aTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case weakenMultAppTreeZero sig (ETerm dom) g b bTree of
                        Nothing -> Nothing
                        Just bTree' ->
                            let bUse' = multTreeUsage bTree'
                                bTy' = tyWk @(ETerm dom) sig Zero g b InsZ bTy
                             in case (eraseShift Zero b, needEvalUseLen aUse) of
                                    (Refl, SameLenCons _ _ lenA) ->
                                        case sameLenR (addCtxLen (scaleCtxLen MMany lenA) (scaleCtxLen MMany (typedUsageLen (multTreeUsage bTree)))) of
                                            Is budget ->
                                                let target = TyLet KMultOne kdom valTy (TyIntAdd aTy bTy') (freshShiftedTy Zero (TPrim PInt)) (LetIndexFresh (TUIntAdd aIdx (freshToTypeUnusedE (freshShiftedE Zero b))))
                                                 in Just (NeedEvalStep target (NEUSpent rv target (NEUIntAddLeft aUse bUse')) (subCtxRefl budget) NLiftIntAddLeft)

-- | Float a spent One let out of the right operand of 'EIntAdd' once the left is a literal.
preserveNeedLiftSpentIntAddRight ::
    forall w db val rTy.
    foreach (sig :: Sig) (g :: List Entry) (dom :: Ty) (n :: Signed) (b :: Expr) ->
    HasKind sig g dom KType ->
    HasType sig g val dom ->
    RValue (eraseTerm val) ->
    HasType sig (ETerm dom : g) b rTy ->
    FreshTy Zero rTy ->
    LetIndexOk TMultOne b ->
    lowerTy rTy :~: TPrim PInt ->
    NeedEvalUse sig (ETerm dom : g) b rTy (UZero : db) ->
    NeedEvalStep sig g (EIntAdd w (ELit (LInt n)) (ELet TMultOne dom val b)) (ELet TMultOne dom val (EIntAdd w (ELit (LInt n)) b)) (TPrim PInt) (addCtx (scaleCtx MMany (zeroCtx g)) (scaleCtx MMany db))
preserveNeedLiftSpentIntAddRight sig g dom n b kdom valTy rv bTy fresh (LetIndexFresh bIdx) eqLower bUse =
    case typeOfD sig (ETerm dom : g) b bTy of
        Is rTyVal ->
            case (lowerFresh rTyVal fresh, eqLower) of
                (Refl, Refl) ->
                    case (scaleZeroCtx MMany g, needEvalUseLen bUse) of
                        (Refl, SameLenCons _ _ lenB) ->
                            case (addCtxZeroL (scaleCtxLen MMany lenB), sameLenR (addCtxLen (scaleCtxLen MMany (zeroCtxLen g)) (scaleCtxLen MMany lenB))) of
                                (Refl, Is budget) ->
                                    let target = TyLet KMultOne kdom valTy (TyIntAdd TyLit bTy) (freshShiftedTy Zero (TPrim PInt)) (LetIndexFresh (TUIntAdd (freshToTypeUnusedE (freshShiftedE Zero (ELit (LInt n)))) bIdx))
                                     in NeedEvalStep target (NEUSpent rv target (NEUIntAddRight (Is (ETerm dom : g)) bUse)) (subCtxRefl budget) NLiftIntAddRight

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Category and CwF laws for weakenings ('Wk') and typed substitution lists
('SubList', 'SubOk'), together with the functorial embedding 'wkToSL' /
'wkToSubOk' / 'wkToSubLogTerms' of general weakenings into substitutions
(Slice 13b-1 / 13b-4).

See Note [Category and CwF laws for weakenings and substitutions].
-}
module DHCore.Dep.Logical.SubstCat (
    -- * Category laws of weakenings
    compWkIdL,
    compWkIdR,
    compWkAssoc,
    wkRArgAt (..),
    wkShiftRArg,
    wkCompRArg,

    -- * Unconditional category and CwF laws of SubList
    lenCompSL,
    compSLAssoc,
    compSLShift,
    actEAtShift0Cons,
    actRArgAtShift0Cons,
    compSLShiftCons,
    actEAtConsVarZero,
    actRArgAtConsCoVarZero,
    actRArgAtConsRCoVarZero,
    actRArgAtUnit,
    actEAtUnit,
    compSLIdL,

    -- * Sorted substitutions and right identity
    SortedSub (..),
    sortedShiftSL,
    compSLIdRSorted,
    sortedSubNoCoer,
    compSLIdRNoCoer,

    -- * Weakening-to-substitution functor
    wkToSL (..),
    lenWkToSL,
    idKWkEntry,
    idEWkEntry,
    actKindWkToSL,
    actTyWkToSL,
    actEWkToSL,
    actRArgWkToSL,
    actEntryWkToSL,
    wkToSubOk,
    wkToSubLogTerms,
    sortedIdSL,
    sortedWkToSL,
    wkToSLId,
    wkToSLComp,
) where

import DHCore.Arith (LE (..), leRefl, leSuccR, leTrans, plusZero, shiftVarLt)
import DHCore.Dep.Context (NoCoer (..))
import DHCore.Dep.Desc (
    Arg4 (..),
    Repl4 (..),
    Tm4 (..),
    VarSort (..),
    shiftArg4 (..),
    shiftArgs4 (..),
    shiftInst4,
    shiftRepl4 (..),
    shiftShift4,
    shiftTm4 (..),
    shiftTms4 (..),
 )
import DHCore.Dep.Lemmas (shiftShiftRArg, substShiftE, substShiftRArg)
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..))
import DHCore.Dep.Logical.SortedComb (SortedIn, argOne, argsCons, argsNil, sCon, sVarAt)
import DHCore.Dep.Logical.SortedId (
    Accepts (..),
    HitFix (..),
    OccArg4 (..),
    OccArgs4 (..),
    OccTm4 (..),
    OccTms4 (..),
    SortedL (..),
    act4 (..),
    headTm4,
    hitShiftN,
    lawTm4,
    shiftReplN4 (..),
 )
import DHCore.Dep.Logical.SortedIdEntry (SortedCtx (..), SortedEntry (..), idSubLogTermsSorted, idSubSorted)
import DHCore.Dep.Logical.SortedIdKernel (
    clsList (..),
    clsOf (..),
    descRs (..),
    descRsShift,
    fixId,
    idLawE,
    idLawRArg,
    lenIdSL,
    lenShiftSL,
    lwcTail,
    mapShift (..),
    shiftTm4NSucc,
    shiftTm4NZero,
    tgtId,
    toActE,
    toActK,
    toActRArg,
    toActTy,
 )
import DHCore.Dep.Logical.SortedKernel (kernelSorted)
import DHCore.Dep.Logical.SortedKernelSpec (KernelSorted (..))
import DHCore.Dep.Logical.SortedLogical (sortedLogicalWfCtx)
import DHCore.Dep.Logical.SortedShift (sortedShift0)
import DHCore.Dep.Logical.SortedSubstAll (dummyTySorted)
import DHCore.Dep.Logical.SortedSubstKernel (sortedUnreflect)
import DHCore.Dep.Logical.SubAction (
    actCoAt (..),
    actEAt (..),
    actEShift,
    actEntryAt (..),
    actKindAt (..),
    actRArgAt (..),
    actRArgShift,
    actRCoAt (..),
    actTyAt (..),
    compSL (..),
    lenSL (..),
    shiftCoAtN (..),
    shiftEAtN (..),
    shiftRCoAtN (..),
 )
import DHCore.Dep.Logical.SubActionCompE (actEComp, actRArgComp)
import DHCore.Dep.Logical.SubActionCon (actCoRefl, actRArgNom, actTyUnit)
import DHCore.Dep.Logical.SubActionWk (actEShiftSL, actEntryShift, actRArgShiftSL, shiftSL (..))
import DHCore.Dep.Logical.Subst (SubLogTerms (..), SubOk (..))
import DHCore.Dep.Logical.SubstCompose (actETy, actRArgRep)
import DHCore.Dep.Logical.SubstId (IdWf (..), idHit, idLth, idLtm, idWfTail, wkSub, wkSubLogTerms)
import DHCore.Dep.Logical.SubstIdList (idE (..), idK (..), idSL (..))
import DHCore.Dep.Logical.Typing (LogicalWfCtx (..))
import DHCore.Dep.Logical.Wk (
    Wk (..),
    WkOk (..),
    compWk (..),
    wkEAt (..),
    wkEntryAt (..),
    wkKindAt (..),
    wkTyAt (..),
 )
import DHCore.Dep.Logical.WkCommute (
    wkEntryAtCoer,
    wkEntryAtCoerR,
    wkEntryAtRet,
    wkEntryAtSizeOrd,
    wkEntryAtSizeSub,
    wkEntryAtTerm,
    wkEntryAtType,
    wkEntryAtTypeR,
 )
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Subst (HitM (..))
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    Kind (..),
    MatchFlag (Unmatchable),
    RArg (..),
    RCo (..),
    TermMode (ModeP),
    Ty (..),
    cohEvidence (..),
    shiftE (..),
    shiftRArg (..),
 )
import DHCore.Dep.Syntax.Desc (
    SynTag,
    toDescE (..),
    toDescEInj,
    toDescK (..),
    toDescKInj,
    toDescRArg (..),
    toDescRArgInj,
    toDescRepl (..),
    toDescTy (..),
    toDescTyInj,
 )
import DHCore.Dep.Syntax.DescLaws (toShiftE, toShiftK, toShiftRArg, toShiftTy)
import DHCore.Dep.Typing (Entry (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Order.Dependent (Neq (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Category and CwF laws for weakenings and substitutions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"DHCore.Dep.Logical.Wk" defines weakenings ('Wk', 'compWk', 'WkOk'), and
"DHCore.Dep.Logical.SubAction", "Subst", "SubstCompose", and "SubstId" define
typed substitution lists ('SubList', 'compSL', 'idSL', 'SubOk', 'SubLogTerms').
This module completes the category and Category-with-Families (CwF) laws
connecting both layers without modifying any existing kernel module:

1. Category laws of 'Wk':
   * 'compWkIdL', 'compWkIdR', and 'compWkAssoc' hold unconditionally by
     structural induction on 'Wk'.
2. Category and CwF laws of 'SubList' and 'SubOk':
   * Associativity ('compSLAssoc'), weakening naturality ('compSLShift'), and
     the CwF projection-beta law ('compSLShiftCons': @p . <sl, t> = sl@) hold
     unconditionally for all 'SubList' values, using 'actEComp' and
     'actRArgComp' from "DHCore.Dep.Logical.SubActionCompE".
   * Left identity ('compSLIdL') holds for every typed substitution
     @SubOk sig gt sl g@ (including coercion entries), because every 'Hit'
     constrains its unused slot to the closed unit witness and 'compSLShiftCons'
     cancels the shifted tail.
   * Right identity ('compSLIdRSorted') holds for every substitution whose
     replacements are sorted in a well-formed target context @gt@ (all sorts,
     including coercions). For contexts with 'NoCoer', 'compSLIdRNoCoer'
     discharges sortedness automatically from 'SubOk' via 'kernelSorted'.
3. Functorial embedding of general weakenings into substitutions:
   * 'wkToSL' maps any weakening @w@ and source context @g@ to a 'SubList':
     @WkId@ maps to @idSL g@, @WkStep w@ maps to @shiftSL (wkToSL w g)@, and
     @WkLift w@ conses the head identity replacement onto the shifted tail.
   * Action agreement ('actKindWkToSL', 'actTyWkToSL', 'actEWkToSL',
     'actRArgWkToSL', 'actEntryWkToSL') proves via one generic 'Tm4' proof
     ('act4WkToSL') that acting with @wkToSL w g@ agrees with @wk*At w@ on
     all sorted syntax at any cutoff @c@.
   * 'wkToSubOk' and 'wkToSubLogTerms' lift any typed weakening @WkOk w g' g@
     to @SubOk@ and @SubLogTerms@.
   * 'wkToSLId' and 'wkToSLComp' prove functoriality: @wkToSL@ preserves
     identities and maps @compWk w1 w2@ to
     @compSL (lenEntries g3) (wkToSL w2 g1) (wkToSL w1 g2)@ across all five
     clauses of 'compWk'.
-}

-- ---------------------------------------------------------------------------
-- 1. Category laws of weakenings
-- ---------------------------------------------------------------------------

-- | Left identity of weakening composition: @compWk WkId w == w@.
compWkIdL :: foreach (w :: Wk) -> compWk WkId w :~: w
compWkIdL _ = Refl

-- | Right identity of weakening composition: @compWk w WkId == w@.
compWkIdR :: foreach (w :: Wk) -> compWk w WkId :~: w
compWkIdR WkId = Refl
compWkIdR (WkStep w) = case compWkIdR w of Refl -> Refl
compWkIdR (WkLift _) = Refl

-- | Associativity of weakening composition.
compWkAssoc ::
    foreach (w1 :: Wk) (w2 :: Wk) (w3 :: Wk) ->
    compWk (compWk w1 w2) w3 :~: compWk w1 (compWk w2 w3)
compWkAssoc WkId _ _ = Refl
compWkAssoc (WkStep w1) w2 w3 = case compWkAssoc w1 w2 w3 of Refl -> Refl
compWkAssoc (WkLift _) WkId _ = Refl
compWkAssoc (WkLift w1) (WkStep w2) w3 = case compWkAssoc w1 w2 w3 of Refl -> Refl
compWkAssoc (WkLift _) (WkLift _) WkId = Refl
compWkAssoc (WkLift w1) (WkLift w2) (WkStep w3) = case compWkAssoc w1 w2 w3 of Refl -> Refl
compWkAssoc (WkLift w1) (WkLift w2) (WkLift w3) = case compWkAssoc w1 w2 w3 of Refl -> Refl

-- | The action of a weakening on a single 'RArg' at cutoff @c@.
wkRArgAt :: Wk -> Nat -> RArg -> RArg
wkRArgAt WkId _ x = x
wkRArgAt (WkStep w) c x = shiftRArg c (wkRArgAt w c x)
wkRArgAt (WkLift w) c x = wkRArgAt w (Succ c) x

-- | 'wkRArgAt' commutes with a shift below the cutoff.
wkShiftRArg ::
    forall (i :: Nat).
    foreach (c :: Nat) ->
    LE i c ->
    foreach (w :: Wk) (t :: RArg) ->
    wkRArgAt w (Succ c) (shiftRArg i t) :~: shiftRArg i (wkRArgAt w c t)
wkShiftRArg _ _ WkId _ = Refl
wkShiftRArg c le (WkStep w) t = case wkShiftRArg c le w t of
    Refl -> shiftShiftRArg le (wkRArgAt w c t)
wkShiftRArg c le (WkLift w) t = wkShiftRArg (Succ c) (leSuccR le) w t

-- | Composition law of 'wkRArgAt'.
wkCompRArg ::
    foreach (w1 :: Wk) (w2 :: Wk) (c :: Nat) (t :: RArg) ->
    wkRArgAt (compWk w1 w2) c t :~: wkRArgAt w1 c (wkRArgAt w2 c t)
wkCompRArg WkId _ _ _ = Refl
wkCompRArg (WkStep w1) w2 c t = case wkCompRArg w1 w2 c t of Refl -> Refl
wkCompRArg (WkLift _) WkId _ _ = Refl
wkCompRArg (WkLift w1) (WkStep w2) c t = case wkCompRArg w1 w2 c t of
    Refl -> case wkShiftRArg c (leRefl c) w1 (wkRArgAt w2 c t) of Refl -> Refl
wkCompRArg (WkLift w1) (WkLift w2) c t = wkCompRArg w1 w2 (Succ c) t

-- ---------------------------------------------------------------------------
-- 2. Unconditional category and CwF laws of SubList
-- ---------------------------------------------------------------------------

-- | Composing two substitution lists preserves the length of the first list.
lenCompSL ::
    foreach (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) ->
    lenSL (compSL n3 sl1 sl2) :~: lenSL sl1
lenCompSL _ SLNil _ = Refl
lenCompSL n3 (SLCons _ _ rest) sl2 = case lenCompSL n3 rest sl2 of Refl -> Refl

-- | Unconditional associativity of 'compSL'.
compSLAssoc ::
    foreach (n4 :: Nat) (sl1 :: SubList) (sl2 :: SubList) (sl3 :: SubList) ->
    compSL n4 sl1 (compSL n4 sl2 sl3) :~: compSL n4 (compSL (lenSL sl3) sl1 sl2) sl3
compSLAssoc _ SLNil _ _ = Refl
compSLAssoc n4 (SLCons k0 e0 rest) sl2 sl3 =
    case actRArgComp Zero n4 sl2 sl3 k0 of
        Refl -> case actEComp Zero n4 sl2 sl3 e0 of
            Refl -> case compSLAssoc n4 rest sl2 sl3 of Refl -> Refl

-- | Shifting the target of a composite list shifts the second list.
compSLShift ::
    foreach (n3 :: Nat) (sl1 :: SubList) (sl2 :: SubList) ->
    shiftSL (compSL n3 sl1 sl2) :~: compSL (Succ n3) sl1 (shiftSL sl2)
compSLShift _ SLNil _ = Refl
compSLShift n3 (SLCons k0 e0 rest) sl2 =
    case actRArgShiftSL Zero n3 sl2 k0 of
        Refl -> case actEShiftSL Zero n3 sl2 e0 of
            Refl -> case compSLShift n3 rest sl2 of Refl -> Refl

-- | Acting with @SLCons k0 e0 rest@ on a shifted expression cancels the head.
actEAtShift0Cons ::
    foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) (x :: Expr) ->
    actEAt n Zero (SLCons k0 e0 rest) (shiftE Zero x) :~: actEAt n Zero rest x
actEAtShift0Cons n k0 e0 rest x =
    case actEShift Zero Zero n LEZero rest x of
        Refl -> substShiftE Zero (cohEvidence k0 e0) (actEAt n Zero rest x)

-- | Acting with @SLCons k0 e0 rest@ on a shifted 'RArg' cancels the head.
actRArgAtShift0Cons ::
    foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) (x :: RArg) ->
    actRArgAt n Zero (SLCons k0 e0 rest) (shiftRArg Zero x) :~: actRArgAt n Zero rest x
actRArgAtShift0Cons n k0 e0 rest x =
    case actRArgShift Zero Zero n LEZero rest x of
        Refl -> substShiftRArg Zero (cohEvidence k0 e0) (actRArgAt n Zero rest x)

-- | CwF projection-beta law: composing a shifted list with @SLCons@ drops the head.
compSLShiftCons ::
    foreach (n3 :: Nat) (sl1 :: SubList) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) ->
    compSL n3 (shiftSL sl1) (SLCons k0 e0 rest) :~: compSL n3 sl1 rest
compSLShiftCons _ SLNil _ _ _ = Refl
compSLShiftCons n3 (SLCons k1 e1 sl1) k0 e0 rest =
    case actRArgAtShift0Cons n3 k0 e0 rest k1 of
        Refl -> case actEAtShift0Cons n3 k0 e0 rest e1 of
            Refl -> case compSLShiftCons n3 sl1 k0 e0 rest of Refl -> Refl

-- | Shifting @EVar Zero@ at any positive cutoff leaves it unchanged.
shiftEAtNVarZero :: foreach (n :: Nat) (c :: Nat) -> shiftEAtN n (Succ c) (EVar Zero) :~: EVar Zero
shiftEAtNVarZero Zero _ = Refl
shiftEAtNVarZero (Succ n) c = case shiftEAtNVarZero n c of Refl -> Refl

-- | Acting at a positive cutoff leaves @EVar Zero@ unchanged.
actEAtPosVarZero :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actEAt n (Succ c) sl (EVar Zero) :~: EVar Zero
actEAtPosVarZero n c SLNil = shiftEAtNVarZero n c
actEAtPosVarZero n c (SLCons _ _ rest) = case actEAtPosVarZero n (Succ c) rest of Refl -> Refl

-- | CwF term-beta law: @actEAt n Zero (SLCons k0 e0 rest) (EVar Zero) == e0@.
actEAtConsVarZero ::
    foreach (n :: Nat) (k0 :: RArg) (e0 :: Expr) (rest :: SubList) ->
    actEAt n Zero (SLCons k0 e0 rest) (EVar Zero) :~: e0
actEAtConsVarZero n _ _ rest = case actEAtPosVarZero n Zero rest of Refl -> Refl

-- | Shifting @CoVar Zero@ at a positive cutoff leaves it unchanged.
shiftCoAtNVarZero :: foreach (n :: Nat) (c :: Nat) -> shiftCoAtN n (Succ c) (CoVar Zero) :~: CoVar Zero
shiftCoAtNVarZero Zero _ = Refl
shiftCoAtNVarZero (Succ n) c = case shiftCoAtNVarZero n c of Refl -> Refl

-- | Acting at a positive cutoff leaves @CoVar Zero@ unchanged.
actCoAtPosVarZero :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actCoAt n (Succ c) sl (CoVar Zero) :~: CoVar Zero
actCoAtPosVarZero n c SLNil = shiftCoAtNVarZero n c
actCoAtPosVarZero n c (SLCons _ _ rest) = case actCoAtPosVarZero n (Succ c) rest of Refl -> Refl

-- | CwF nominal coercion-beta law.
actRArgAtConsCoVarZero ::
    foreach (n :: Nat) (co :: Co) (e0 :: Expr) (rest :: SubList) ->
    actRArgAt n Zero (SLCons (RANom co) e0 rest) (RANom (CoVar Zero)) :~: RANom co
actRArgAtConsCoVarZero n co e0 rest =
    case actRArgNom n Zero (SLCons (RANom co) e0 rest) (CoVar Zero) of
        Refl -> case actCoAtPosVarZero n Zero rest of Refl -> Refl

-- | Shifting @RCoVar Zero@ at a positive cutoff leaves it unchanged.
shiftRCoAtNVarZero :: foreach (n :: Nat) (c :: Nat) -> shiftRCoAtN n (Succ c) (RCoVar Zero) :~: RCoVar Zero
shiftRCoAtNVarZero Zero _ = Refl
shiftRCoAtNVarZero (Succ n) c = case shiftRCoAtNVarZero n c of Refl -> Refl

-- | Acting at a positive cutoff leaves @RCoVar Zero@ unchanged.
actRCoAtPosVarZero :: foreach (n :: Nat) (c :: Nat) (sl :: SubList) -> actRCoAt n (Succ c) sl (RCoVar Zero) :~: RCoVar Zero
actRCoAtPosVarZero n c SLNil = shiftRCoAtNVarZero n c
actRCoAtPosVarZero n c (SLCons _ _ rest) = case actRCoAtPosVarZero n (Succ c) rest of Refl -> Refl

-- | CwF representational coercion-beta law.
actRArgAtConsRCoVarZero ::
    foreach (n :: Nat) (rco :: RCo) (e0 :: Expr) (rest :: SubList) ->
    actRArgAt n Zero (SLCons (RARep rco) e0 rest) (RARep (RCoVar Zero)) :~: RARep rco
actRArgAtConsRCoVarZero n rco e0 rest =
    case actRArgRep n Zero (SLCons (RARep rco) e0 rest) (RCoVar Zero) of
        Refl -> case actRCoAtPosVarZero n Zero rest of Refl -> Refl

-- | Closed dummy type @forall (a :: Type). a -> a@, matching "DHCore.Dep.Logical.SubstIdList".
type UnitBody =
    TAll
        ModeP
        (TTm (EMatch Unmatchable))
        KType
        (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))

-- | Acting on the closed dummy evidence @RANom (CoRefl UnitBody)@ leaves it fixed.
actRArgAtUnit ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) ->
    actRArgAt n c sl (RANom (CoRefl UnitBody)) :~: RANom (CoRefl UnitBody)
actRArgAtUnit n c sl =
    case actRArgNom n c sl (CoRefl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) of
        Refl -> case actCoRefl n c sl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) of
            Refl -> case actTyUnit n c sl of Refl -> Refl

-- | Acting on the closed dummy expression @ETy UnitBody@ leaves it fixed.
actEAtUnit ::
    foreach (n :: Nat) (c :: Nat) (sl :: SubList) ->
    actEAt n c sl (ETy UnitBody) :~: ETy UnitBody
actEAtUnit n c sl =
    case actETy n c sl (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))) of
        Refl -> case actTyUnit n c sl of Refl -> Refl

-- | Left identity of substitution composition for every typed substitution.
compSLIdL ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) ->
    SubOk sig gt sl g ->
    compSL (lenEntries gt) (idSL g) sl :~: sl
compSLIdL _ _ [] SLNil SONil = Refl
compSLIdL sig gt (en : g) (SLCons k0 e0 rest) (SOCons so hit lth) =
    case compSLShiftCons (lenEntries gt) (idSL g) k0 e0 rest of
        Refl -> case compSLIdL sig gt g rest so of
            Refl -> case en of
                EType _ -> case hit of
                    HitType _ _ ->
                        case actRArgAtUnit (lenEntries gt) Zero (SLCons k0 e0 rest) of
                            Refl -> case actEAtConsVarZero (lenEntries gt) k0 e0 rest of Refl -> Refl
                ETerm _ -> case hit of
                    HitTerm _ _ ->
                        case actRArgAtUnit (lenEntries gt) Zero (SLCons k0 e0 rest) of
                            Refl -> case actEAtConsVarZero (lenEntries gt) k0 e0 rest of Refl -> Refl
                ERet _ -> case hit of
                    HitRet _ _ ->
                        case actRArgAtUnit (lenEntries gt) Zero (SLCons k0 e0 rest) of
                            Refl -> case actEAtConsVarZero (lenEntries gt) k0 e0 rest of Refl -> Refl
                ETypeR _ -> case hit of
                    HitTypeR _ _ _ ->
                        case actRArgAtUnit (lenEntries gt) Zero (SLCons k0 e0 rest) of
                            Refl -> case actEAtConsVarZero (lenEntries gt) k0 e0 rest of Refl -> Refl
                ECoer _ _ -> case hit of
                    HitCoer (Is co) _ ->
                        case actRArgAtConsCoVarZero (lenEntries gt) co e0 rest of
                            Refl -> case actEAtUnit (lenEntries gt) Zero (SLCons k0 e0 rest) of Refl -> Refl
                ECoerR _ _ -> case hit of
                    HitRep (Is rco) _ ->
                        case actRArgAtConsRCoVarZero (lenEntries gt) rco e0 rest of
                            Refl -> case actEAtUnit (lenEntries gt) Zero (SLCons k0 e0 rest) of Refl -> Refl
                ESizeOrd _ -> case lth of {}
                ESizeSub _ _ -> case lth of {}

-- ---------------------------------------------------------------------------
-- 3. Sorted substitutions and right identity
-- ---------------------------------------------------------------------------

-- | Every replacement pair in a substitution list is sorted in the target context.
type SortedSub :: List Entry -> SubList -> Type
data SortedSub g sl where
    SSNil :: SortedSub g SLNil
    SSCons ::
        SortedIn g (toDescRArg k0) ->
        SortedIn g (toDescE e0) ->
        SortedSub g rest ->
        SortedSub g (SLCons k0 e0 rest)

-- | Shifting a sorted substitution list past one new entry keeps it sorted.
sortedShiftSL ::
    forall g.
    foreach (b :: Entry) (sl :: SubList) ->
    SortedSub g sl ->
    SortedSub (b : g) (shiftSL sl)
sortedShiftSL _ SLNil SSNil = SSNil
sortedShiftSL b (SLCons k0 e0 rest) (SSCons sk se sr) =
    SSCons
        (case toShiftRArg Zero k0 of Refl -> sortedShift0 @(clsOf b) (toDescRArg k0) sk)
        (case toShiftE Zero e0 of Refl -> sortedShift0 @(clsOf b) (toDescE e0) se)
        (sortedShiftSL b rest sr)

-- | Right identity of substitution composition for any sorted substitution list.
compSLIdRSorted ::
    forall sig.
    foreach (gt :: List Entry) (sl :: SubList) ->
    LogicalWfCtx sig gt ->
    SortedSub gt sl ->
    compSL (lenEntries gt) sl (idSL gt) :~: sl
compSLIdRSorted _ SLNil _ SSNil = Refl
compSLIdRSorted gt (SLCons k0 e0 rest) wfGt (SSCons sk se sr) =
    case idLawRArg gt k0 wfGt sk of
        Refl -> case idLawE gt e0 wfGt se of
            Refl -> case compSLIdRSorted gt rest wfGt sr of Refl -> Refl

-- | The closed dummy evidence @RANom (CoRefl UnitBody)@ is sorted in every context.
dummyRArgSorted :: foreach (g :: List Entry) -> SortedIn g (toDescRArg (RANom (CoRefl UnitBody)))
dummyRArgSorted g =
    sCon
        ( argsCons
            ( argOne
                ( sCon
                    (argsCons (argOne (dummyTySorted Zero (clsList g))) (argsNil (clsList g)))
                )
            )
            (argsNil (clsList g))
        )

-- | The closed dummy expression @ETy UnitBody@ is sorted in every context.
dummyExprSorted :: foreach (g :: List Entry) -> SortedIn g (toDescE (ETy UnitBody))
dummyExprSorted g =
    sCon (argsCons (argOne (dummyTySorted Zero (clsList g))) (argsNil (clsList g)))

-- | Any typed substitution out of a 'NoCoer' context is sorted in a well-formed target.
sortedSubNoCoer ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) ->
    LogicalWfCtx sig gt ->
    NoCoer g ->
    SubOk sig gt sl g ->
    SortedSub gt sl
sortedSubNoCoer _ _ [] SLNil _ NCNil SONil = SSNil
sortedSubNoCoer sig gt (_ : g) (SLCons _ _ rest) wfGt nc (SOCons so hit _) =
    let cx = sortedLogicalWfCtx kernelSorted sig gt wfGt
     in case kernelSorted of
            KernelSorted hk ht _ _ -> case (nc, hit) of
                (NCType nc', HitType (Is t) kd) ->
                    SSCons
                        (dummyRArgSorted gt)
                        (sortedUnreflect t (hk sig gt cx t kd))
                        (sortedSubNoCoer sig gt g rest wfGt nc' so)
                (NCTerm nc', HitTerm (Is e) d) ->
                    SSCons
                        (dummyRArgSorted gt)
                        (ht sig gt cx e d)
                        (sortedSubNoCoer sig gt g rest wfGt nc' so)
                (NCRet nc', HitRet (Is e) d) ->
                    SSCons
                        (dummyRArgSorted gt)
                        (ht sig gt cx e d)
                        (sortedSubNoCoer sig gt g rest wfGt nc' so)
                (NCTypeR nc', HitTypeR (Is t) kd _) ->
                    SSCons
                        (dummyRArgSorted gt)
                        (sortedUnreflect t (hk sig gt cx t kd))
                        (sortedSubNoCoer sig gt g rest wfGt nc' so)

-- | Right identity of substitution composition for any typed substitution out of a 'NoCoer' context.
compSLIdRNoCoer ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) ->
    LogicalWfCtx sig gt ->
    NoCoer g ->
    SubOk sig gt sl g ->
    compSL (lenEntries gt) sl (idSL gt) :~: sl
compSLIdRNoCoer sig gt g sl wfGt nc so =
    compSLIdRSorted gt sl wfGt (sortedSubNoCoer sig gt g sl wfGt nc so)

-- ---------------------------------------------------------------------------
-- 4. Functorial embedding of general weakenings into substitutions
-- ---------------------------------------------------------------------------

-- | Embed a weakening @w@ and source context @g@ as a substitution list.
wkToSL :: Wk -> List Entry -> SubList
wkToSL WkId g = idSL g
wkToSL (WkStep w) g = shiftSL (wkToSL w g)
wkToSL (WkLift _) [] = SLNil
wkToSL (WkLift w) (en : g) = SLCons (idK en) (idE en) (shiftSL (wkToSL w g))

-- | 'wkToSL' has the length of the source context.
lenWkToSL ::
    foreach (w :: Wk) (g' :: List Entry) (g :: List Entry) ->
    WkOk w g' g ->
    lenSL (wkToSL w g) :~: lenEntries g
lenWkToSL WkId g _ WkOkId = lenIdSL g
lenWkToSL (WkStep w) (_ : g') g (WkOkStep _ wo) =
    case lenShiftSL (wkToSL w g) of
        Refl -> lenWkToSL w g' g wo
lenWkToSL (WkLift w) (_ : g') (_ : g) (WkOkLift wo) =
    case lenShiftSL (wkToSL w g) of
        Refl -> case lenWkToSL w g' g wo of Refl -> Refl

-- | Weakening an entry preserves its identity evidence replacement 'idK'.
idKWkEntry :: foreach (w :: Wk) (c :: Nat) (en :: Entry) -> idK (wkEntryAt w c en) :~: idK en
idKWkEntry w c (EType k) = case wkEntryAtType @c @k w of Refl -> Refl
idKWkEntry w c (ETerm a) = case wkEntryAtTerm @c @a w of Refl -> Refl
idKWkEntry w c (ERet a) = case wkEntryAtRet @c @a w of Refl -> Refl
idKWkEntry w c (ETypeR a) = case wkEntryAtTypeR @c @a w of Refl -> Refl
idKWkEntry w c (ECoer t1 t2) = case wkEntryAtCoer @c @t1 @t2 w of Refl -> Refl
idKWkEntry w c (ECoerR t1 t2) = case wkEntryAtCoerR @c @t1 @t2 w of Refl -> Refl
idKWkEntry w c (ESizeOrd p) = case wkEntryAtSizeOrd @c @p w of Refl -> Refl
idKWkEntry w c (ESizeSub a b) = case wkEntryAtSizeSub @c @a @b w of Refl -> Refl

-- | Weakening an entry preserves its identity expression replacement 'idE'.
idEWkEntry :: foreach (w :: Wk) (c :: Nat) (en :: Entry) -> idE (wkEntryAt w c en) :~: idE en
idEWkEntry w c (EType k) = case wkEntryAtType @c @k w of Refl -> Refl
idEWkEntry w c (ETerm a) = case wkEntryAtTerm @c @a w of Refl -> Refl
idEWkEntry w c (ERet a) = case wkEntryAtRet @c @a w of Refl -> Refl
idEWkEntry w c (ETypeR a) = case wkEntryAtTypeR @c @a w of Refl -> Refl
idEWkEntry w c (ECoer t1 t2) = case wkEntryAtCoer @c @t1 @t2 w of Refl -> Refl
idEWkEntry w c (ECoerR t1 t2) = case wkEntryAtCoerR @c @t1 @t2 w of Refl -> Refl
idEWkEntry w c (ESizeOrd p) = case wkEntryAtSizeOrd @c @p w of Refl -> Refl
idEWkEntry w c (ESizeSub a b) = case wkEntryAtSizeSub @c @a @b w of Refl -> Refl

-- | Weakening action on generic 'Tm4' terms.
wkTm4 :: forall {tag}. Wk -> Nat -> Tm4 tag -> Tm4 tag
wkTm4 WkId _ t = t
wkTm4 (WkStep w) c t = shiftTm4 c (wkTm4 w c t)
wkTm4 (WkLift w) c t = wkTm4 w (Succ c) t

-- | Embed 'wkKindAt' as 'wkTm4'.
toWkK :: foreach (w :: Wk) (c :: Nat) (k :: Kind) -> toDescK (wkKindAt w c k) :~: wkTm4 w c (toDescK k)
toWkK WkId _ _ = Refl
toWkK (WkStep w) c k = case toShiftK c (wkKindAt w c k) of
    Refl -> case toWkK w c k of Refl -> Refl
toWkK (WkLift w) c k = toWkK w (Succ c) k

-- | Embed 'wkTyAt' as 'wkTm4'.
toWkTy :: foreach (w :: Wk) (c :: Nat) (t :: Ty) -> toDescTy (wkTyAt w c t) :~: wkTm4 w c (toDescTy t)
toWkTy WkId _ _ = Refl
toWkTy (WkStep w) c t = case toShiftTy c (wkTyAt w c t) of
    Refl -> case toWkTy w c t of Refl -> Refl
toWkTy (WkLift w) c t = toWkTy w (Succ c) t

-- | Embed 'wkEAt' as 'wkTm4'.
toWkE :: foreach (w :: Wk) (c :: Nat) (e :: Expr) -> toDescE (wkEAt w c e) :~: wkTm4 w c (toDescE e)
toWkE WkId _ _ = Refl
toWkE (WkStep w) c e = case toShiftE c (wkEAt w c e) of
    Refl -> case toWkE w c e of Refl -> Refl
toWkE (WkLift w) c e = toWkE w (Succ c) e

-- | Embed 'wkRArgAt' as 'wkTm4'.
toWkRArg :: foreach (w :: Wk) (c :: Nat) (r :: RArg) -> toDescRArg (wkRArgAt w c r) :~: wkTm4 w c (toDescRArg r)
toWkRArg WkId _ _ = Refl
toWkRArg (WkStep w) c r = case toShiftRArg c (wkRArgAt w c r) of
    Refl -> case toWkRArg w c r of Refl -> Refl
toWkRArg (WkLift w) c r = toWkRArg w (Succ c) r

-- | Lift 'LE' under 'Succ'.
succLE :: forall {a :: Nat} {b :: Nat}. LE a b -> LE (Succ a) (Succ b)
succLE = LESucc

-- | Shifting a variable at any cutoff never decreases it.
shiftVarLe :: foreach (c :: Nat) (x :: Nat) -> LE x (shiftVar c x)
shiftVarLe Zero x = leSuccR (leRefl x)
shiftVarLe (Succ _) Zero = LEZero
shiftVarLe (Succ c) (Succ x) = succLE (shiftVarLe c x)

-- | Shifting a generic term at @d > k@ preserves 'OccTm4' at @k@.
occShiftAboveGe ::
    forall {tag} cls.
    foreach (k :: Nat) (d :: Nat) ->
    LE (Succ k) d ->
    foreach (u :: Tm4 tag) ->
    OccTm4 k cls u ->
    OccTm4 k cls (shiftTm4 d u)
occShiftAboveGe _ d _ (DVar _ x) (OccNeq4 (NeqLt lt)) =
    OccNeq4 (NeqLt (leTrans lt (shiftVarLe d x)))
occShiftAboveGe _ d le (DVar _ x) (OccNeq4 (NeqGt lt)) =
    case shiftVarLt d x (leTrans (leSuccR lt) le) of Refl -> OccNeq4 (NeqGt lt)
occShiftAboveGe k d le (DVar _ _) (OccHit4 acc) =
    case shiftVarLt d k le of Refl -> OccHit4 acc
occShiftAboveGe k d le (DCon _ as) (OccCon4 oas) = OccCon4 (occShiftAboveGeArgs k d le as oas)

-- | 'occShiftAboveGe' on term lists.
occShiftAboveGeTms ::
    forall {tag} cls.
    foreach (k :: Nat) (d :: Nat) ->
    LE (Succ k) d ->
    foreach (us :: List (Tm4 tag)) ->
    OccTms4 k cls us ->
    OccTms4 k cls (shiftTms4 d us)
occShiftAboveGeTms _ _ _ [] OccTmsNil4 = OccTmsNil4
occShiftAboveGeTms k d le (u : us) (OccTmsCons4 ou ous) =
    OccTmsCons4 (occShiftAboveGe k d le u ou) (occShiftAboveGeTms k d le us ous)

-- | 'occShiftAboveGe' on constructor fields.
occShiftAboveGeArg ::
    forall {tag} cls.
    foreach (k :: Nat) (d :: Nat) ->
    LE (Succ k) d ->
    foreach (a :: Arg4 tag) ->
    OccArg4 k cls a ->
    OccArg4 k cls (shiftArg4 d a)
occShiftAboveGeArg k d le (AOne u) (OccOne4 ou) = OccOne4 (occShiftAboveGe k d le u ou)
occShiftAboveGeArg k d le (AMany us) (OccMany4 ous) = OccMany4 (occShiftAboveGeTms k d le us ous)
occShiftAboveGeArg k d le (AUnder a) (OccUnder4 oa) = OccUnder4 (occShiftAboveGeArg (Succ k) (Succ d) (succLE le) a oa)

-- | 'occShiftAboveGe' on lists of constructor fields.
occShiftAboveGeArgs ::
    forall {tag} cls.
    foreach (k :: Nat) (d :: Nat) ->
    LE (Succ k) d ->
    foreach (as :: List (Arg4 tag)) ->
    OccArgs4 k cls as ->
    OccArgs4 k cls (shiftArgs4 d as)
occShiftAboveGeArgs _ _ _ [] OccArgsNil4 = OccArgsNil4
occShiftAboveGeArgs k d le (a : as) (OccArgsCons4 oa oas) =
    OccArgsCons4 (occShiftAboveGeArg k d le a oa) (occShiftAboveGeArgs k d le as oas)

-- | Weakening a generic term at @d > k@ preserves 'OccTm4' at @k@.
occWkAbove ::
    forall {tag} cls.
    foreach (k :: Nat) (d :: Nat) ->
    LE (Succ k) d ->
    foreach (w :: Wk) (u :: Tm4 tag) ->
    OccTm4 k cls u ->
    OccTm4 k cls (wkTm4 w d u)
occWkAbove _ _ _ WkId _ o = o
occWkAbove k d le (WkStep w) u o =
    occShiftAboveGe k d le (wkTm4 w d u) (occWkAbove k d le w u o)
occWkAbove k d le (WkLift w) u o = occWkAbove k (Succ d) (leSuccR le) w u o

-- | Commuting two shifts on a generic 'Repl4'.
shiftShiftRepl4 ::
    forall {tag} (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (r :: Repl4 tag) ->
    shiftRepl4 (Succ c) (shiftRepl4 i r) :~: shiftRepl4 i (shiftRepl4 c r)
shiftShiftRepl4 le (Repl4 t co rco e so ss) =
    case shiftShift4 le t of
        Refl -> case shiftShift4 le co of
            Refl -> case shiftShift4 le rco of
                Refl -> case shiftShift4 le e of
                    Refl -> case shiftShift4 le so of
                        Refl -> case shiftShift4 le ss of Refl -> Refl

-- | Iterated zero-shift commutes with one more zero-shift.
shiftReplN4Shift0 ::
    forall {tag}.
    foreach (c :: Nat) (r :: Repl4 tag) ->
    shiftReplN4 c (shiftRepl4 Zero r) :~: shiftRepl4 Zero (shiftReplN4 c r)
shiftReplN4Shift0 Zero _ = Refl
shiftReplN4Shift0 (Succ c) r = case shiftReplN4Shift0 c r of Refl -> Refl

-- | Shifting at @c@ after @c@ zero-shifts equals @c@ zero-shifts after one zero-shift.
shiftRepl4AtC ::
    forall {tag}.
    foreach (c :: Nat) (r :: Repl4 tag) ->
    shiftRepl4 c (shiftReplN4 c r) :~: shiftRepl4 Zero (shiftReplN4 c r)
shiftRepl4AtC Zero _ = Refl
shiftRepl4AtC (Succ c) r =
    case shiftShiftRepl4 @Zero @c LEZero (shiftReplN4 c r) of
        Refl -> case shiftRepl4AtC c r of Refl -> Refl

-- | 'act4' on a shifted replacement list commutes with 'shiftTm4'.
act4MapShift ::
    forall {tag}.
    foreach (c :: Nat) (n :: Nat) (rs :: List (Repl4 tag)) (t :: Tm4 tag) ->
    act4 (Succ n) c (mapShift rs) t :~: shiftTm4 c (act4 n c rs t)
act4MapShift c n [] t = shiftTm4NSucc n c t
act4MapShift c n (r : rs) t =
    case act4MapShift (Succ c) n rs t of
        Refl -> case shiftReplN4Shift0 c r of
            Refl -> case shiftRepl4AtC c r of
                Refl -> case shiftInst4 c c (leRefl c) (shiftReplN4 c r) (act4 n (Succ c) rs t) of Refl -> Refl

-- | Single-entry 'HitFix' witness for the head of a 'LogicalWfCtx'.
idHitFix ::
    forall sig g.
    foreach (en :: Entry) ->
    LogicalWfCtx sig (en : g) ->
    HitFix (clsOf en) (toDescRepl (cohEvidence (idK en) (idE en))) Zero
idHitFix _ (LWCType _) = HitTm
idHitFix _ (LWCTypeIdx _ _) = HitTm
idHitFix _ (LWCTerm _ _) = HitTm
idHitFix _ (LWCTermPrim _) = HitTm
idHitFix _ (LWCRet _ _) = HitTm
idHitFix _ (LWCTypeR _ _) = HitTm
idHitFix _ (LWCCoer _ _ _) = HitCo
idHitFix _ (LWCCoerR _ _ _) = HitRCo

-- | Generic action agreement: acting with @wkToSL w g@ equals @wkTm4 w@ on sorted syntax.
act4WkToSL ::
    forall sig.
    foreach (c :: Nat) (w :: Wk) (g' :: List Entry) (g :: List Entry) (t :: Tm4 SynTag) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedL c (clsList g) t ->
    act4 (lenEntries g') c (descRs (wkToSL w g)) t :~: wkTm4 w c t
act4WkToSL c WkId g _ t WkOkId lw s =
    case lawTm4 (lenEntries g) c Zero (descRs (idSL g)) t (tgtId g) (fixId g lw) s of
        Refl -> shiftTm4NZero c t
act4WkToSL c (WkStep w) (_ : g') g t (WkOkStep _ wo) lw s =
    case descRsShift (wkToSL w g) of
        Refl -> case act4MapShift c (lenEntries g') (descRs (wkToSL w g)) t of
            Refl -> case act4WkToSL c w g' g t wo lw s of Refl -> Refl
act4WkToSL c (WkLift w) (_ : g') (en : g) t (WkOkLift wo) lw (SortCons oc st) =
    case descRsShift (wkToSL w g) of
        Refl -> case act4MapShift (Succ c) (lenEntries g') (descRs (wkToSL w g)) t of
            Refl -> case act4WkToSL (Succ c) w g' g t wo (lwcTail lw) st of
                Refl ->
                    let u = wkTm4 w (Succ c) t
                        ocU = occWkAbove c (Succ c) (leRefl (Succ c)) w t oc
                     in case shiftTm4NSucc Zero (Succ c) u of
                            Refl -> case shiftTm4NZero (Succ c) u of
                                Refl -> case headTm4 c Zero (plus c Zero) u (plusZero c) (hitShiftN c (idHitFix en lw)) ocU of
                                    Refl -> shiftTm4NZero c u

-- | Action agreement on 'Kind': acting with @wkToSL w g@ equals @wkKindAt w@.
actKindWkToSL ::
    forall sig.
    foreach (c :: Nat) (w :: Wk) (g' :: List Entry) (g :: List Entry) (k :: Kind) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedL c (clsList g) (toDescK k) ->
    actKindAt (lenEntries g') c (wkToSL w g) k :~: wkKindAt w c k
actKindWkToSL c w g' g k wo lw s =
    toDescKInj (actKindAt (lenEntries g') c (wkToSL w g) k) (wkKindAt w c k) $
        case toActK (lenEntries g') c (wkToSL w g) k of
            Refl -> case toWkK w c k of
                Refl -> act4WkToSL c w g' g (toDescK k) wo lw s

-- | Action agreement on 'Ty': acting with @wkToSL w g@ equals @wkTyAt w@.
actTyWkToSL ::
    forall sig.
    foreach (c :: Nat) (w :: Wk) (g' :: List Entry) (g :: List Entry) (t :: Ty) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedL c (clsList g) (toDescTy t) ->
    actTyAt (lenEntries g') c (wkToSL w g) t :~: wkTyAt w c t
actTyWkToSL c w g' g t wo lw s =
    toDescTyInj (actTyAt (lenEntries g') c (wkToSL w g) t) (wkTyAt w c t) $
        case toActTy (lenEntries g') c (wkToSL w g) t of
            Refl -> case toWkTy w c t of
                Refl -> act4WkToSL c w g' g (toDescTy t) wo lw s

-- | Action agreement on 'Expr': acting with @wkToSL w g@ equals @wkEAt w@.
actEWkToSL ::
    forall sig.
    foreach (c :: Nat) (w :: Wk) (g' :: List Entry) (g :: List Entry) (e :: Expr) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedL c (clsList g) (toDescE e) ->
    actEAt (lenEntries g') c (wkToSL w g) e :~: wkEAt w c e
actEWkToSL c w g' g e wo lw s =
    toDescEInj (actEAt (lenEntries g') c (wkToSL w g) e) (wkEAt w c e) $
        case toActE (lenEntries g') c (wkToSL w g) e of
            Refl -> case toWkE w c e of
                Refl -> act4WkToSL c w g' g (toDescE e) wo lw s

-- | Action agreement on 'RArg': acting with @wkToSL w g@ equals @wkRArgAt w@.
actRArgWkToSL ::
    forall sig.
    foreach (c :: Nat) (w :: Wk) (g' :: List Entry) (g :: List Entry) (r :: RArg) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedL c (clsList g) (toDescRArg r) ->
    actRArgAt (lenEntries g') c (wkToSL w g) r :~: wkRArgAt w c r
actRArgWkToSL c w g' g r wo lw s =
    toDescRArgInj (actRArgAt (lenEntries g') c (wkToSL w g) r) (wkRArgAt w c r) $
        case toActRArg (lenEntries g') c (wkToSL w g) r of
            Refl -> case toWkRArg w c r of
                Refl -> act4WkToSL c w g' g (toDescRArg r) wo lw s

-- | Action agreement on a sorted 'Entry' at cutoff 'Zero'.
actEntryWkToSL ::
    forall sig.
    foreach (w :: Wk) (g' :: List Entry) (g :: List Entry) (en :: Entry) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedEntry g en ->
    actEntryAt (lenEntries g') Zero (wkToSL w g) en :~: wkEntryAt w Zero en
actEntryWkToSL w g' g (EType k) wo lw (SEType sk) =
    case actKindWkToSL Zero w g' g k wo lw sk of
        Refl -> case wkEntryAtType @Zero @k w of Refl -> Refl
actEntryWkToSL w g' g (ETerm a) wo lw (SETerm sa) =
    case actTyWkToSL Zero w g' g a wo lw sa of
        Refl -> case wkEntryAtTerm @Zero @a w of Refl -> Refl
actEntryWkToSL w g' g (ERet a) wo lw (SERet sa) =
    case actTyWkToSL Zero w g' g a wo lw sa of
        Refl -> case wkEntryAtRet @Zero @a w of Refl -> Refl
actEntryWkToSL w g' g (ETypeR a) wo lw (SETypeR sa) =
    case actTyWkToSL Zero w g' g a wo lw sa of
        Refl -> case wkEntryAtTypeR @Zero @a w of Refl -> Refl
actEntryWkToSL w g' g (ECoer t1 t2) wo lw (SECoer s1 s2) =
    case actTyWkToSL Zero w g' g t1 wo lw s1 of
        Refl -> case actTyWkToSL Zero w g' g t2 wo lw s2 of
            Refl -> case wkEntryAtCoer @Zero @t1 @t2 w of Refl -> Refl
actEntryWkToSL w g' g (ECoerR t1 t2) wo lw (SECoerR s1 s2) =
    case actTyWkToSL Zero w g' g t1 wo lw s1 of
        Refl -> case actTyWkToSL Zero w g' g t2 wo lw s2 of
            Refl -> case wkEntryAtCoerR @Zero @t1 @t2 w of Refl -> Refl
actEntryWkToSL w g' g (ESizeOrd p) wo lw (SESizeOrd sp) =
    case actTyWkToSL Zero w g' g p wo lw sp of
        Refl -> case wkEntryAtSizeOrd @Zero @p w of Refl -> Refl
actEntryWkToSL w g' g (ESizeSub a b) wo lw (SESizeSub sa sb) =
    case actTyWkToSL Zero w g' g a wo lw sa of
        Refl -> case actTyWkToSL Zero w g' g b wo lw sb of
            Refl -> case wkEntryAtSizeSub @Zero @a @b w of Refl -> Refl

-- | Embed any typed weakening @WkOk w g' g@ as a typed substitution @SubOk@.
wkToSubOk ::
    foreach (sig :: Sig) (w :: Wk) (g' :: List Entry) (g :: List Entry) ->
    WkOk w g' g ->
    LogicalWfCtx sig g' ->
    IdWf sig g' ->
    LogicalWfCtx sig g ->
    IdWf sig g ->
    SubOk sig g' (wkToSL w g) g
wkToSubOk sig WkId g _ WkOkId lw _ _ idG =
    idSubSorted sig g (sortedLogicalWfCtx kernelSorted sig g lw) lw idG
wkToSubOk sig (WkStep w) (b : g') g (WkOkStep _ wo) lw' idG' lw idG =
    wkSub sig g' g (wkToSL w g) b (wkToSubOk sig w g' g wo (lwcTail lw') (idWfTail idG') lw idG)
wkToSubOk sig (WkLift w) (en' : g') (en : g) (WkOkLift wo) lw' idG' lw idG =
    case sortedLogicalWfCtx kernelSorted sig (en : g) lw of
        SCCons se _ ->
            case actEntryShift Zero (lenEntries g') (wkToSL w g) en of
                Refl -> case actEntryWkToSL w g' g en wo (lwcTail lw) se of
                    Refl -> case idKWkEntry w Zero en of
                        Refl -> case idEWkEntry w Zero en of
                            Refl ->
                                SOCons
                                    (wkSub sig g' g (wkToSL w g) en' (wkToSubOk sig w g' g wo (lwcTail lw') (idWfTail idG') (lwcTail lw) (idWfTail idG)))
                                    (idHit sig g' en' idG')
                                    (idLth sig g' en' idG')

-- | Embed any typed weakening @WkOk w g' g@ as logical term hits @SubLogTerms@.
wkToSubLogTerms ::
    foreach (sig :: Sig) (w :: Wk) (g' :: List Entry) (g :: List Entry) ->
    WkOk w g' g ->
    LogicalWfCtx sig g' ->
    IdWf sig g' ->
    LogicalWfCtx sig g ->
    IdWf sig g ->
    SubLogTerms sig g' (wkToSL w g) g
wkToSubLogTerms sig WkId g _ WkOkId lw _ _ idG =
    idSubLogTermsSorted sig g (sortedLogicalWfCtx kernelSorted sig g lw) lw idG
wkToSubLogTerms sig (WkStep w) (b : g') g (WkOkStep _ wo) lw' idG' lw idG =
    wkSubLogTerms
        sig
        g'
        g
        (wkToSL w g)
        b
        (wkToSubOk sig w g' g wo (lwcTail lw') (idWfTail idG') lw idG)
        (wkToSubLogTerms sig w g' g wo (lwcTail lw') (idWfTail idG') lw idG)
wkToSubLogTerms sig (WkLift w) (en' : g') (en : g) (WkOkLift wo) lw' idG' lw idG =
    case sortedLogicalWfCtx kernelSorted sig (en : g) lw of
        SCCons se _ ->
            case actEntryShift Zero (lenEntries g') (wkToSL w g) en of
                Refl -> case actEntryWkToSL w g' g en wo (lwcTail lw) se of
                    Refl -> case idKWkEntry w Zero en of
                        Refl -> case idEWkEntry w Zero en of
                            Refl ->
                                SLTCons
                                    ( wkSubLogTerms
                                        sig
                                        g'
                                        g
                                        (wkToSL w g)
                                        en'
                                        (wkToSubOk sig w g' g wo (lwcTail lw') (idWfTail idG') (lwcTail lw) (idWfTail idG))
                                        (wkToSubLogTerms sig w g' g wo (lwcTail lw') (idWfTail idG') (lwcTail lw) (idWfTail idG))
                                    )
                                    (idLtm sig g' en' idG')

-- | Weakening an entry preserves its 'Cls'.
clsOfWkEntry :: foreach (w :: Wk) (c :: Nat) (en :: Entry) -> clsOf (wkEntryAt w c en) :~: clsOf en
clsOfWkEntry w c (EType k) = case wkEntryAtType @c @k w of Refl -> Refl
clsOfWkEntry w c (ETerm a) = case wkEntryAtTerm @c @a w of Refl -> Refl
clsOfWkEntry w c (ERet a) = case wkEntryAtRet @c @a w of Refl -> Refl
clsOfWkEntry w c (ETypeR a) = case wkEntryAtTypeR @c @a w of Refl -> Refl
clsOfWkEntry w c (ECoer t1 t2) = case wkEntryAtCoer @c @t1 @t2 w of Refl -> Refl
clsOfWkEntry w c (ECoerR t1 t2) = case wkEntryAtCoerR @c @t1 @t2 w of Refl -> Refl
clsOfWkEntry w c (ESizeOrd p) = case wkEntryAtSizeOrd @c @p w of Refl -> Refl
clsOfWkEntry w c (ESizeSub a b) = case wkEntryAtSizeSub @c @a @b w of Refl -> Refl

-- | The head identity evidence replacement is sorted when the head entry has the same class.
sortedHeadIdK ::
    forall sig g0.
    foreach (g :: List Entry) (en :: Entry) (en' :: Entry) ->
    clsOf en' :~: clsOf en ->
    LogicalWfCtx sig (en : g0) ->
    SortedIn (en' : g) (toDescRArg (idK en))
sortedHeadIdK g (EType _) en' _ (LWCType _) = dummyRArgSorted (en' : g)
sortedHeadIdK g (EType _) en' _ (LWCTypeIdx _ _) = dummyRArgSorted (en' : g)
sortedHeadIdK g (ETerm _) en' _ (LWCTerm _ _) = dummyRArgSorted (en' : g)
sortedHeadIdK g (ETerm _) en' _ (LWCTermPrim _) = dummyRArgSorted (en' : g)
sortedHeadIdK g (ERet _) en' _ (LWCRet _ _) = dummyRArgSorted (en' : g)
sortedHeadIdK g (ETypeR _) en' _ (LWCTypeR _ _) = dummyRArgSorted (en' : g)
sortedHeadIdK g (ECoer _ _) en' eq (LWCCoer _ _ _) =
    sCon
        ( argsCons
            (argOne (case eq of Refl -> sVarAt @VCo (en' : g) Zero Zero AccCo))
            (argsNil (clsList (en' : g)))
        )
sortedHeadIdK g (ECoerR _ _) en' eq (LWCCoerR _ _ _) =
    sCon
        ( argsCons
            (argOne (case eq of Refl -> sVarAt @VRCo (en' : g) Zero Zero AccRCo))
            (argsNil (clsList (en' : g)))
        )

-- | The head identity expression replacement is sorted when the head entry has the same class.
sortedHeadIdE ::
    forall sig g0.
    foreach (g :: List Entry) (en :: Entry) (en' :: Entry) ->
    clsOf en' :~: clsOf en ->
    LogicalWfCtx sig (en : g0) ->
    SortedIn (en' : g) (toDescE (idE en))
sortedHeadIdE g (EType _) en' eq (LWCType _) = case eq of Refl -> sVarAt @VEx (en' : g) Zero Zero AccEx
sortedHeadIdE g (EType _) en' eq (LWCTypeIdx _ _) = case eq of Refl -> sVarAt @VEx (en' : g) Zero Zero AccEx
sortedHeadIdE g (ETerm _) en' eq (LWCTerm _ _) = case eq of Refl -> sVarAt @VEx (en' : g) Zero Zero AccEx
sortedHeadIdE g (ETerm _) en' eq (LWCTermPrim _) = case eq of Refl -> sVarAt @VEx (en' : g) Zero Zero AccEx
sortedHeadIdE g (ERet _) en' eq (LWCRet _ _) = case eq of Refl -> sVarAt @VEx (en' : g) Zero Zero AccEx
sortedHeadIdE g (ETypeR _) en' eq (LWCTypeR _ _) = case eq of Refl -> sVarAt @VEx (en' : g) Zero Zero AccEx
sortedHeadIdE g (ECoer _ _) en' _ (LWCCoer _ _ _) = dummyExprSorted (en' : g)
sortedHeadIdE g (ECoerR _ _) en' _ (LWCCoerR _ _ _) = dummyExprSorted (en' : g)

-- | The identity list of any well-formed logical context is sorted.
sortedIdSL ::
    forall sig.
    foreach (g :: List Entry) ->
    LogicalWfCtx sig g ->
    SortedSub g (idSL g)
sortedIdSL [] LWCNil = SSNil
sortedIdSL (en : g) lw =
    SSCons
        (sortedHeadIdK g en en Refl lw)
        (sortedHeadIdE g en en Refl lw)
        (sortedShiftSL en (idSL g) (sortedIdSL g (lwcTail lw)))

-- | The substitution image of any typed weakening is sorted in the target context.
sortedWkToSL ::
    forall sig.
    foreach (w :: Wk) (g' :: List Entry) (g :: List Entry) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    SortedSub g' (wkToSL w g)
sortedWkToSL WkId g _ WkOkId lw = sortedIdSL g lw
sortedWkToSL (WkStep w) (b : g') g (WkOkStep _ wo) lw =
    sortedShiftSL b (wkToSL w g) (sortedWkToSL w g' g wo lw)
sortedWkToSL (WkLift w) (en' : g') (en : g) (WkOkLift wo) lw =
    SSCons
        (sortedHeadIdK g' en en' (clsOfWkEntry w Zero en) lw)
        (sortedHeadIdE g' en en' (clsOfWkEntry w Zero en) lw)
        (sortedShiftSL en' (wkToSL w g) (sortedWkToSL w g' g wo (lwcTail lw)))

-- | Acting on @idK en@ with a cons list whose head has @(idK en, idE en)@ returns @idK en@.
actHeadIdK ::
    forall sig g0.
    foreach (n :: Nat) (en :: Entry) (rest :: SubList) ->
    LogicalWfCtx sig (en : g0) ->
    actRArgAt n Zero (SLCons (idK en) (idE en) rest) (idK en) :~: idK en
actHeadIdK n (EType k) rest (LWCType _) = actRArgAtUnit n Zero (SLCons (idK (EType k)) (idE (EType k)) rest)
actHeadIdK n (EType k) rest (LWCTypeIdx _ _) = actRArgAtUnit n Zero (SLCons (idK (EType k)) (idE (EType k)) rest)
actHeadIdK n (ETerm a) rest (LWCTerm _ _) = actRArgAtUnit n Zero (SLCons (idK (ETerm a)) (idE (ETerm a)) rest)
actHeadIdK n (ETerm a) rest (LWCTermPrim _) = actRArgAtUnit n Zero (SLCons (idK (ETerm a)) (idE (ETerm a)) rest)
actHeadIdK n (ERet a) rest (LWCRet _ _) = actRArgAtUnit n Zero (SLCons (idK (ERet a)) (idE (ERet a)) rest)
actHeadIdK n (ETypeR a) rest (LWCTypeR _ _) = actRArgAtUnit n Zero (SLCons (idK (ETypeR a)) (idE (ETypeR a)) rest)
actHeadIdK n (ECoer _ _) rest (LWCCoer _ _ _) =
    actRArgAtConsCoVarZero
        n
        (CoVar Zero)
        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        rest
actHeadIdK n (ECoerR _ _) rest (LWCCoerR _ _ _) =
    actRArgAtConsRCoVarZero
        n
        (RCoVar Zero)
        (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero))))
        rest

-- | Acting on @idE en@ with a cons list whose head has @(idK en, idE en)@ returns @idE en@.
actHeadIdE ::
    forall sig g0.
    foreach (n :: Nat) (en :: Entry) (rest :: SubList) ->
    LogicalWfCtx sig (en : g0) ->
    actEAt n Zero (SLCons (idK en) (idE en) rest) (idE en) :~: idE en
actHeadIdE n (EType k) rest (LWCType _) = actEAtConsVarZero n (idK (EType k)) (EVar Zero) rest
actHeadIdE n (EType k) rest (LWCTypeIdx _ _) = actEAtConsVarZero n (idK (EType k)) (EVar Zero) rest
actHeadIdE n (ETerm a) rest (LWCTerm _ _) = actEAtConsVarZero n (idK (ETerm a)) (EVar Zero) rest
actHeadIdE n (ETerm a) rest (LWCTermPrim _) = actEAtConsVarZero n (idK (ETerm a)) (EVar Zero) rest
actHeadIdE n (ERet a) rest (LWCRet _ _) = actEAtConsVarZero n (idK (ERet a)) (EVar Zero) rest
actHeadIdE n (ETypeR a) rest (LWCTypeR _ _) = actEAtConsVarZero n (idK (ETypeR a)) (EVar Zero) rest
actHeadIdE n (ECoer t1 t2) rest (LWCCoer _ _ _) =
    actEAtUnit
        n
        Zero
        (SLCons (idK (ECoer t1 t2)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) rest)
actHeadIdE n (ECoerR t1 t2) rest (LWCCoerR _ _ _) =
    actEAtUnit
        n
        Zero
        (SLCons (idK (ECoerR t1 t2)) (ETy (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TVar Zero) (TVar Zero)))) rest)

-- | Left identity of 'compSL' on the substitution image of any typed weakening.
compSLIdLWk ::
    forall sig.
    foreach (w :: Wk) (g' :: List Entry) (g :: List Entry) ->
    WkOk w g' g ->
    LogicalWfCtx sig g ->
    compSL (lenEntries g') (idSL g) (wkToSL w g) :~: wkToSL w g
compSLIdLWk WkId g _ WkOkId lw = compSLIdRSorted g (idSL g) lw (sortedIdSL g lw)
compSLIdLWk (WkStep w) (_ : g') g (WkOkStep _ wo) lw =
    case compSLShift (lenEntries g') (idSL g) (wkToSL w g) of
        Refl -> case compSLIdLWk w g' g wo lw of Refl -> Refl
compSLIdLWk (WkLift w) (_ : g') (en : g) (WkOkLift wo) lw =
    case actHeadIdK (Succ (lenEntries g')) en (shiftSL (wkToSL w g)) lw of
        Refl -> case actHeadIdE (Succ (lenEntries g')) en (shiftSL (wkToSL w g)) lw of
            Refl -> case compSLShiftCons (Succ (lenEntries g')) (idSL g) (idK en) (idE en) (shiftSL (wkToSL w g)) of
                Refl -> case compSLShift (lenEntries g') (idSL g) (wkToSL w g) of
                    Refl -> case compSLIdLWk w g' g wo (lwcTail lw) of Refl -> Refl

-- | Functoriality on identities: @wkToSL WkId g == idSL g@.
wkToSLId :: foreach (g :: List Entry) -> wkToSL WkId g :~: idSL g
wkToSLId _ = Refl

-- | Functoriality on composition: @wkToSL@ sends @compWk w1 w2@ to @compSL@.
wkToSLComp ::
    forall sig.
    foreach (w1 :: Wk) (w2 :: Wk) (g3 :: List Entry) (g2 :: List Entry) (g1 :: List Entry) ->
    WkOk w1 g3 g2 ->
    WkOk w2 g2 g1 ->
    LogicalWfCtx sig g2 ->
    LogicalWfCtx sig g1 ->
    wkToSL (compWk w1 w2) g1 :~: compSL (lenEntries g3) (wkToSL w2 g1) (wkToSL w1 g2)
wkToSLComp WkId w2 g2 _ g1 WkOkId wo2 lw2 lw1 =
    case compSLIdRSorted g2 (wkToSL w2 g1) lw2 (sortedWkToSL w2 g2 g1 wo2 lw1) of Refl -> Refl
wkToSLComp (WkStep w1) w2 (_ : g3) g2 g1 (WkOkStep _ wo1) wo2 lw2 lw1 =
    case wkToSLComp w1 w2 g3 g2 g1 wo1 wo2 lw2 lw1 of
        Refl -> compSLShift (lenEntries g3) (wkToSL w2 g1) (wkToSL w1 g2)
wkToSLComp (WkLift w1) WkId g3 g1 _ wo1 WkOkId _ lw1 =
    case compSLIdLWk (WkLift w1) g3 g1 wo1 lw1 of Refl -> Refl
wkToSLComp (WkLift w1) (WkStep w2) (_ : g3) (en : g2) g1 (WkOkLift wo1) (WkOkStep _ wo2) lw2 lw1 =
    case compSLShiftCons (Succ (lenEntries g3)) (wkToSL w2 g1) (idK en) (idE en) (shiftSL (wkToSL w1 g2)) of
        Refl -> case compSLShift (lenEntries g3) (wkToSL w2 g1) (wkToSL w1 g2) of
            Refl -> case wkToSLComp w1 w2 g3 g2 g1 wo1 wo2 (lwcTail lw2) lw1 of Refl -> Refl
wkToSLComp (WkLift w1) (WkLift w2) (_ : g3) (_ : g2) (en1 : g1) (WkOkLift wo1) (WkOkLift wo2) lw2 lw1 =
    case idKWkEntry w2 Zero en1 of
        Refl -> case idEWkEntry w2 Zero en1 of
            Refl -> case actHeadIdK (Succ (lenEntries g3)) en1 (shiftSL (wkToSL w1 g2)) lw1 of
                Refl -> case actHeadIdE (Succ (lenEntries g3)) en1 (shiftSL (wkToSL w1 g2)) lw1 of
                    Refl -> case compSLShiftCons (Succ (lenEntries g3)) (wkToSL w2 g1) (idK en1) (idE en1) (shiftSL (wkToSL w1 g2)) of
                        Refl -> case compSLShift (lenEntries g3) (wkToSL w2 g1) (wkToSL w1 g2) of
                            Refl -> case wkToSLComp w1 w2 g3 g2 g1 wo1 wo2 (lwcTail lw2) (lwcTail lw1) of Refl -> Refl

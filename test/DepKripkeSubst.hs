{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for Slices 13b–13d:

* "DHCore.Dep.Logical.SubstCat": category laws of weakenings ('Wk'),
  unconditional category and CwF laws of 'SubList', typed identity laws of
  'SubOk', and the functorial embedding 'wkToSL' / 'wkToSubOk' /
  'wkToSubLogTerms'.
* "DHCore.Dep.Logical.Open.ErasePassC1": zero-'C1Mismatch' fused Pass C1
  fundamental lemma and strengthened closed and open Pass C1 erasure soundness.
* "DHCore.Dep.KindSubstTrial": Slice 13d measurement trial of 'Wk' and
  'KernelSubOk' for main-kernel 'WfKind' and 'HasKind' judgments plus the
  single-entry bridge with "DHCore.Dep.AppendixC.VecSubst".
-}
module DepKripkeSubst (kripkeSubstTests) where

import DHCore.Dep.AppendixC.VecSubst (SubItem (..), VecSubstOk)
import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Context (Is (..), NoCoer (..))
import DHCore.Dep.Desc (VarSort (..))
import DHCore.Dep.EraseThm (RTerm (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstRNil)
import DHCore.Dep.Fresh (FreshTy (..))
import DHCore.Dep.Hilbert.SystemTCompile (recognizeLogicalHasType0)
import DHCore.Dep.KindSubstTrial (
    KernelSubOk (..),
    kernelHasKindSubOk,
    kernelHasKindSubOk0,
    kernelHasKindWkExt,
    kernelHasKindWkOk,
    kernelSubSingleToVec,
    kernelWfKindSubOk,
    kernelWfKindSubOk0,
    kernelWfKindWkExt,
    kernelWfKindWkOk,
    ksubOkLen,
    subOkToKernel,
    vecSingleToKernelSub,
 )
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..), SubList (..), lenEntries)
import DHCore.Dep.Logical.Open.ErasePassC1 (
    FixFree,
    OpenPassC1ObsOk (..),
    PassC1Fund0Ok (..),
    PassC1Fund1 (..),
    PassC1Fund1Ok (..),
    PassC1Obs (..),
    PassC1ObsOk (..),
    checkFixFree,
    eraseSoundPassC1,
    eraseSoundPassC1FixFree,
    openEraseSoundPassC1FixFree,
    passC1FundE1,
    passC1FundE1FixFree,
    passC1FundEFixFree,
 )
import DHCore.Dep.Logical.Open.EraseRel (ProofErased (..), RelE1 (..))
import DHCore.Dep.Logical.Open.EraseSound (
    Obs (..),
    ObservedR (..),
    RObs (..),
    RObsList (..),
    SObs (..),
    SObsList (..),
    eqObs,
    firstOrder,
 )
import DHCore.Dep.Logical.Open.FundEraseBase (FundE (..), FundE1 (..), RelPart (..), RelSub (..))
import DHCore.Dep.Logical.Positivity (LogicalSig, checkLogicalSig)
import DHCore.Dep.Logical.Skeleton (skel0)
import DHCore.Dep.Logical.SortedComb (argOne, argsCons, argsNil, sCon, sVarAt)
import DHCore.Dep.Logical.SortedId (Accepts (..))
import DHCore.Dep.Logical.SortedIdEntry (SortedEntry (..))
import DHCore.Dep.Logical.SortedIdKernel (clsList)
import DHCore.Dep.Logical.SubAction (actEAt (..), actKindAt (..), actRArgAt (..), actTyAt (..), compSL)
import DHCore.Dep.Logical.SubActionWk (shiftSL)
import DHCore.Dep.Logical.Subst (SubLogTerms, SubOk (..))
import DHCore.Dep.Logical.SubstCat (
    SortedSub,
    actEAtConsVarZero,
    actEAtShift0Cons,
    actEAtUnit,
    actEWkToSL,
    actEntryWkToSL,
    actKindWkToSL,
    actRArgAtConsCoVarZero,
    actRArgAtConsRCoVarZero,
    actRArgAtShift0Cons,
    actRArgAtUnit,
    actRArgWkToSL,
    actTyWkToSL,
    compSLAssoc,
    compSLIdL,
    compSLIdRNoCoer,
    compSLIdRSorted,
    compSLShift,
    compSLShiftCons,
    compWkAssoc,
    compWkIdL,
    compWkIdR,
    lenCompSL,
    lenWkToSL,
    sortedIdSL,
    sortedWkToSL,
    wkCompRArg,
    wkShiftRArg,
    wkToSL (..),
    wkToSLComp,
    wkToSLId,
    wkToSubLogTerms,
    wkToSubOk,
 )
import DHCore.Dep.Logical.SubstId (IdWf (..))
import DHCore.Dep.Logical.SubstIdList (idSL (..))
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalAltsOk (..),
    LogicalHasType (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalRuntimeTypeH (..),
    LogicalSlotsOk (..),
    LogicalWfCtx (..),
    logicalToHasType,
 )
import DHCore.Dep.Logical.TypingRegularity (logicalRegularity0)
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), WkOk (..))
import DHCore.Dep.Roles (HasLeastRoles (..), LeastRoles, inferLeastRoles)
import DHCore.Dep.Sig (Con (..), Decl (..), Lookup (..), RoleTable, Sig, Slot (..))
import DHCore.Dep.Subst (HitM (..))
import DHCore.Dep.Syntax (Co (..), Expr (..), KTyClass (..), KType, KVal, Kind (..), LevityVal (..), MatchFlag (..), RArg (..), RCo (..), SlotTag (..), SortTyCon (..), TermMode (..), Ty (..), TypeHeadLifted, kType, tArrLifted)
import DHCore.Dep.Typing (Entry (..), HasKind (..), HasTypeM (TyMatch), LookupEntry (..), SlotMultsOk (SlotMultsNil), WfKind (..), WfKindValHead (..), WfSig, liftedResult)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Count steps in a reflexive-transitive reduction trace.
starSteps :: Star r a b -> Int
starSteps StarRefl = 0
starSteps (StarStep _ rest) = 1 + starSteps rest

-- | Count source steps in an observation.
sobsCount :: SObs sig e o -> Int
sobsCount (SObsCon st fs) = starSteps st + sobsListCount fs
sobsCount (SObsLit st) = starSteps st
sobsCount (SObsMatch st) = starSteps st
sobsCount (SObsCast st o) = starSteps st + sobsCount o
sobsCount (SObsCastR st o) = starSteps st + sobsCount o

-- | Count source steps across field observations.
sobsListCount :: SObsList sig es os -> Int
sobsListCount SObsNil = 0
sobsListCount (SObsCons o os) = sobsCount o + sobsListCount os

-- | Count runtime steps in an observation.
robsCount :: RObs r o -> Int
robsCount (RObsCon st fs) = starSteps st + robsListCount fs
robsCount (RObsLit st) = starSteps st

-- | Count runtime steps across runtime field observations.
robsListCount :: RObsList rs os -> Int
robsListCount RObsNil = 0
robsListCount (RObsCons o os) = robsCount o + robsListCount os

-- | Type synonym for the sample signature with @Nat@ (0), @Box@ (1), and @Unit@ (2).
type PassC1Sig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkDecl [KType] [MkCon [SField TMultMany (TVar Zero)]]
    , MkDecl [] [MkCon []]
    ]

-- | Sample signature with @Nat@ (0), @Box@ (1), and @Unit@ (2).
passC1Sig :: Sig
passC1Sig =
    [ MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]
    , MkDecl [kType] [MkCon [SField TMultMany (TVar Zero)]]
    , MkDecl [] [MkCon []]
    ]

-- | Fuel for 'firstOrder' checks on small inductive datatypes.
foFuel :: Nat
foFuel = Succ (Succ (Succ (Succ Zero)))

-- ---------------------------------------------------------------------------
-- 1. SubstCat tests (Slice 13b-1 / 13b-4)
-- ---------------------------------------------------------------------------

-- | Verify 'Wk' category laws and 'wkRArgAt' laws on concrete weakenings.
testWkCategory :: Bool
testWkCategory =
    let w1 = WkLift (WkStep WkId)
        w2 = WkStep (WkLift WkId)
        w3 = WkLift (WkLift WkId)
        ra = RANom (CoVar (Succ Zero))
     in case ( compWkIdL w1
             , compWkIdR w2
             , compWkAssoc w1 w2 w3
             , wkShiftRArg Zero LEZero w1 ra
             , wkCompRArg w1 w2 Zero ra
             ) of
            (Refl, Refl, Refl, Refl, Refl) -> True

-- | Verify unconditional 'SubList' category and CwF projection-beta laws.
testSubListCategory :: Bool
testSubListCategory =
    let dummyRA = RANom (CoRefl TMatchability)
        dummyE = ETy TMatchability
        sl1 = SLCons dummyRA (EVar Zero) (SLCons (RANom (CoVar Zero)) dummyE SLNil)
        sl2 = SLCons dummyRA (EVar (Succ Zero)) (SLCons (RARep (RCoVar Zero)) dummyE SLNil)
        sl3 = SLCons dummyRA (EVar Zero) SLNil
     in case ( lenCompSL (Succ (Succ Zero)) sl1 sl2
             , compSLAssoc (Succ Zero) sl1 sl2 sl3
             , compSLShift (Succ Zero) sl1 sl2
             , actEAtShift0Cons (Succ Zero) dummyRA (EVar Zero) sl2 (EVar Zero)
             , actRArgAtShift0Cons (Succ Zero) dummyRA (EVar Zero) sl2 (RANom (CoVar Zero))
             , compSLShiftCons (Succ Zero) sl1 dummyRA (EVar Zero) sl2
             , actEAtConsVarZero (Succ Zero) dummyRA (EVar (Succ Zero)) sl2
             , actRArgAtConsCoVarZero (Succ Zero) (CoVar (Succ Zero)) dummyE sl2
             , actRArgAtConsRCoVarZero (Succ Zero) (RCoVar (Succ Zero)) dummyE sl2
             , actRArgAtUnit (Succ Zero) Zero sl1
             , actEAtUnit (Succ Zero) Zero sl1
             ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) -> True

-- | Type-level synonyms for the sample contexts in 'testWkToSLFunctor'.
type Ctx2 = [ETerm (TVar Zero), EType KType]

type Ctx3 = [ETerm (TVar (Succ Zero)), EType KType, EType KType]
type Ctx4 = [EType KType, ETerm (TVar (Succ Zero)), EType KType, EType KType]

-- | Verify typed 'SubOk' identity laws and the functorial 'wkToSL' embedding.
testWkToSLFunctor :: Bool
testWkToSLFunctor =
    let lw0 :: LogicalWfCtx [] []
        lw0 = LWCNil
        lw1 :: LogicalWfCtx [] [EType KType]
        lw1 = LWCType lw0
        lw2 :: LogicalWfCtx [] Ctx2
        lw2 = LWCTerm (LKVarT EHere) lw1
        lw11 :: LogicalWfCtx [] [EType KType, EType KType]
        lw11 = LWCType lw1
        lw3 :: LogicalWfCtx [] Ctx3
        lw3 = LWCTerm (LKVarT (EThere EHere)) lw11
        lw4 :: LogicalWfCtx [] Ctx4
        lw4 = LWCType lw3
        iw1 :: IdWf [] [EType KType]
        iw1 = IWType IWNil
        iw2 :: IdWf [] Ctx2
        iw2 = IWTerm (LLiftedResult (LKVarT EHere)) iw1
        iw3 :: IdWf [] Ctx3
        iw3 = IWTerm (LLiftedResult (LKVarT (EThere EHere))) (IWType iw1)
        iw4 :: IdWf [] Ctx4
        iw4 = IWType iw3
        nc2 :: NoCoer Ctx2
        nc2 = NCTerm (NCType NCNil)
        woStep :: WkOk (WkStep WkId) [EType KType, EType KType] [EType KType]
        woStep = WkOkStep (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) WkOkId
        woLiftStep :: WkOk (WkLift (WkStep WkId)) Ctx3 Ctx2
        woLiftStep = WkOkLift woStep
        woStepId :: WkOk (WkStep WkId) Ctx4 Ctx3
        woStepId = WkOkStep (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) WkOkId
        soLiftStep :: SubOk [] Ctx3 (wkToSL (WkLift (WkStep WkId)) Ctx2) Ctx2
        soLiftStep =
            wkToSubOk
                []
                (WkLift (WkStep WkId))
                [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                woLiftStep
                lw3
                iw3
                lw2
                iw2
        sltLiftStep :: SubLogTerms [] Ctx3 (wkToSL (WkLift (WkStep WkId)) Ctx2) Ctx2
        sltLiftStep =
            wkToSubLogTerms
                []
                (WkLift (WkStep WkId))
                [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                woLiftStep
                lw3
                iw3
                lw2
                iw2
        soComp :: SubOk [] Ctx4 (wkToSL (WkStep WkId) Ctx3) Ctx3
        soComp =
            wkToSubOk
                []
                (WkStep WkId)
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                woStepId
                lw4
                iw4
                lw3
                iw3
        sId2 :: SortedSub Ctx2 (idSL Ctx2)
        sId2 = sortedIdSL [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] lw2
        sWk :: SortedSub Ctx3 (wkToSL (WkLift (WkStep WkId)) Ctx2)
        sWk =
            sortedWkToSL
                (WkLift (WkStep WkId))
                [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                woLiftStep
                lw2
        sTyVar1 = sVarAt @VTy [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] Zero (Succ Zero) AccTy
        cs2 = clsList [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
        sEVar0 = sVarAt @VEx [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] Zero Zero AccEx
        sRA =
            sCon
                ( argsCons
                    (argOne (sCon (argsCons (argOne sTyVar1) (argsNil cs2))))
                    (argsNil cs2)
                )
        sEn = SETerm sTyVar1
     in case ( lenWkToSL (WkLift (WkStep WkId)) [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] woLiftStep
             , wkToSLId [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
             , compSLIdL [] [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (wkToSL (WkLift (WkStep WkId)) [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]) soLiftStep
             , compSLIdRSorted [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (wkToSL (WkLift (WkStep WkId)) [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]) lw3 sWk
             , compSLIdRNoCoer [] [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (wkToSL (WkLift (WkStep WkId)) [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]) lw3 nc2 soLiftStep
             , compSLIdRSorted [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (idSL [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]) lw2 sId2
             , wkToSLComp (WkStep WkId) (WkLift (WkStep WkId)) [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] woStepId woLiftStep lw3 lw2
             , actKindWkToSL Zero (WkLift (WkStep WkId)) [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ Zero))) woLiftStep lw2 (sCon (argsCons (argOne (sCon (argsCons (argOne (sCon (argsCons (argOne (sCon (argsNil cs2))) (argsNil cs2)))) (argsNil cs2)))) (argsCons (argOne sTyVar1) (argsNil cs2))))
             , actTyWkToSL Zero (WkLift (WkStep WkId)) [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (TVar (Succ Zero)) woLiftStep lw2 sTyVar1
             , actEWkToSL Zero (WkLift (WkStep WkId)) [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (EVar Zero) woLiftStep lw2 sEVar0
             , actRArgWkToSL Zero (WkLift (WkStep WkId)) [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (RANom (CoRefl (TVar (Succ Zero)))) woLiftStep lw2 sRA
             , actEntryWkToSL (WkLift (WkStep WkId)) [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (ETerm (TVar (Succ Zero))) woLiftStep lw2 sEn
             ) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                (soComp, sltLiftStep, lenEntries ([] :: List Entry), compSL (lenEntries [ETerm (TVar (Succ Zero)), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]) (shiftSL (idSL [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))])) (wkToSL (WkLift (WkStep WkId)) [ETerm (TVar Zero), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))])) `seq` True

-- ---------------------------------------------------------------------------
-- 2. Open.ErasePassC1 tests (Slice 13b-5)
-- ---------------------------------------------------------------------------

-- | Verify 'checkFixFree' accepts fix-free expressions and rejects 'EFix'.
testCheckFixFree :: Bool
testCheckFixFree =
    let eGood = ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]]
        eFix = EFix (tArrLifted ModeP (TTm (EMatch Unmatchable)) TMultMany (TCon Zero) (TCon Zero)) (ELam ModeP TMultMany (TCon Zero) (EVar Zero))
        okGood = case checkFixFree eGood of
            Just Refl -> True
            Nothing -> False
        okFix = case checkFixFree eFix of
            Just _ -> False
            Nothing -> True
     in okGood && okFix

-- | Check that a 'ProofErased' derivation starts with 'PECaseProof'.
isPECaseProof :: ProofErased sig e r -> Bool
isPECaseProof (PECaseProof _ _ _) = True
isPECaseProof _ = False

-- | Run 'eraseSoundPassC1' and 'eraseSoundPassC1FixFree' on a closed term.
runClosedPassC1 ::
    foreach (sig :: Sig) (e :: Expr) ->
    Obs ->
    Bool ->
    Bool
runClosedPassC1 sig e expectedObs expectZeroRuntimeSteps =
    case checkClosed sig e of
        Nothing -> False
        Just (Checked ws a d) -> case checkLogicalSig sig of
            Nothing -> False
            Just ls -> case inferLeastRoles sig ws of
                HasLeastRoles rt lr -> case recognizeLogicalHasType0 sig e a d of
                    Nothing -> False
                    Just dl -> case firstOrder sig rt foFuel (skel0 sig rt a) of
                        Nothing -> False
                        Just fo -> case checkFixFree e of
                            Nothing -> False
                            Just ff ->
                                let ok1 = case eraseSoundPassC1 sig rt ws ls lr e a fo dl of
                                        PassC1Obs _ _ (Left ()) -> False
                                        PassC1Obs _ pe (Right (ObservedR o so ro)) ->
                                            eqObs expectedObs o
                                                && sobsCount so > 0
                                                && (if expectZeroRuntimeSteps then robsCount ro == 0 && isPECaseProof pe else robsCount ro > 0)
                                    ok2 = case eraseSoundPassC1FixFree sig rt ws ls lr e a ff fo dl of
                                        PassC1ObsOk _ pe (ObservedR o so ro) ->
                                            eqObs expectedObs o
                                                && sobsCount so > 0
                                                && (if expectZeroRuntimeSteps then robsCount ro == 0 && isPECaseProof pe else robsCount ro > 0)
                                 in ok1 && ok2

-- | Verify closed Pass C1 soundness (proof-case removal, retained case, beta) and Level-1 Pass C1.
testErasePassC1Closed :: Bool
testErasePassC1Closed =
    let zObs = OCon (Succ Zero) Zero []
        sObs o = OCon (Succ Zero) (Succ Zero) [o]
        eZ = ECon Zero Zero [] [] [] [] []
        eS x = ECon Zero (Succ Zero) [] [TagTm] [] [] [x]
        eMkUnit = ECon (Succ (Succ Zero)) Zero [] [] [] [] []
        eUnitCase = ECase TMultMany eMkUnit (TCon Zero) [eS eZ]
        eBoxCase = ECase TMultMany (ECon (Succ Zero) Zero [TCon Zero] [TagTm] [] [] [eZ]) (TCon Zero) [ELam ModeP TMultMany (TCon Zero) (eS (EVar Zero))]
        eBeta = EApp (ELam ModeP TMultMany (TCon Zero) (eS (EVar Zero))) (eS eZ)
        dPolyId :: forall sig. LogicalHasType sig [] L1 (ETLam ModeP KType (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TAll ModeP (TTm (EMatch Unmatchable)) KType (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TVar Zero) (TVar Zero)))
        dPolyId =
            LTyTLamType
                (LK0To1 (LKArr (KTm TyMatch (liftedResult KMatchability) Refl) KMultMany (LKVarT EHere) (LKVarT EHere)))
                (LTyLam KMultMany (LKVarT EHere) (LTyVar EHere (LLiftedResult (LK0To1 (LKVarT (EThere EHere))))) (FreshTyFlag Zero (TVar (Succ Zero)) Refl) (LLiftedResultH (LK0To1 (LKVarT EHere))))
        okL1 = case wfSig passC1Sig of
            Nothing -> False
            Just ws -> case checkLogicalSig passC1Sig of
                Nothing -> False
                Just ls -> case inferLeastRoles passC1Sig ws of
                    HasLeastRoles rt lr ->
                        let okA = case passC1FundE1 passC1Sig rt ws ls lr [] (ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TAll ModeP (TTm (EMatch Unmatchable)) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TVar Zero) (TVar Zero))) dPolyId of
                                PassC1Fund1 _ _ (Right (FundE1 f)) -> f SLNil [] RSubNil `seq` True
                                PassC1Fund1 _ _ (Left ()) -> False
                            okB = case passC1FundE1FixFree passC1Sig rt ws ls lr [] (ETLam ModeP (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (ELam ModeP TMultMany (TVar Zero) (EVar Zero))) (TAll ModeP (TTm (EMatch Unmatchable)) (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TArr ModeP (TTm (EMatch Unmatchable)) TMultMany (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) (TVar Zero) (TVar Zero))) Refl dPolyId of
                                PassC1Fund1Ok _ _ (FundE1 f) -> f SLNil [] RSubNil `seq` True
                         in okA && okB
     in runClosedPassC1 passC1Sig eUnitCase (sObs zObs) True
            && runClosedPassC1 passC1Sig eBoxCase (sObs zObs) False
            && runClosedPassC1 passC1Sig eBeta (sObs (sObs zObs)) False
            && okL1

-- | Build a single-entry closing 'RelSub' from a closed fix-free @Nat@ derivation.
mkNatRelSub ::
    foreach (sig :: Sig) (rt :: RoleTable) (eArg :: Expr) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    FixFree eArg ->
    LogicalHasType sig [] L0 eArg (TCon Zero) ->
    (foreach (rArg :: RTerm) -> RelSub sig rt [ETerm (TCon Zero)] (SLCons (RANom (CoRefl TMatchability)) eArg SLNil) [rArg] -> Bool) ->
    Bool
mkNatRelSub sig rt eArg ws ls lr ff dArg k =
    case passC1FundEFixFree sig rt ws ls lr [] eArg (TCon Zero) ff dArg of
        PassC1Fund0Ok (Is rArg) _ (FundE fArg) ->
            case psubstRNil Zero rArg of
                Refl ->
                    k
                        rArg
                        ( RSubCons
                            RSubNil
                            (HitTerm (Is eArg) (logicalToHasType sig dArg))
                            LTHTerm
                            (RPTerm (RE1Base (logicalRegularity0 sig [] eArg (TCon Zero) dArg) (fArg SLNil [] RSubNil)))
                        )

-- | Verify open Pass C1 erasure soundness: erase once, instantiate at @Z@ and @S Z@.
testErasePassC1Open :: Bool
testErasePassC1Open =
    let zObs = OCon (Succ Zero) Zero []
        sObs o = OCon (Succ Zero) (Succ Zero) [o]
        -- Open term in g = [ETerm (TCon Zero)]: case MkUnit of MkUnit -> S (EVar 0)
        kNat :: LogicalKind PassC1Sig [ETerm (TCon Zero)] L0 (TCon Zero) KType
        kNat = LKConApp (Is Zero) (Is []) LHere LKArgsNil
        dMkUnit :: LogicalHasType PassC1Sig [ETerm (TCon Zero)] L0 (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon (Succ (Succ Zero)))
        dMkUnit = LTyCon (LThere (LThere LHere)) LHere LKArgsNil LSlotsNil
        dVar0 :: LogicalHasType PassC1Sig [ETerm (TCon Zero)] L0 (EVar Zero) (TCon Zero)
        dVar0 = LTyVar EHere (LLiftedResult kNat)
        dSuccVar0 :: LogicalHasType PassC1Sig [ETerm (TCon Zero)] L0 (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]) (TCon Zero)
        dSuccVar0 = LTyCon LHere (LThere LHere) LKArgsNil (LSlotsField (KCon LHere) dVar0 LSlotsNil)
        dOpenCase :: LogicalHasType PassC1Sig [ETerm (TCon Zero)] L0 (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]]) (TCon Zero)
        dOpenCase = LTyCase KMultMany dMkUnit (LThere (LThere LHere)) LKArgsNil (LLiftedResultH kNat) (LAltsCons SlotMultsNil dSuccVar0 LAltsNil)
        -- Closed arguments Z and S Z
        dZ :: LogicalHasType PassC1Sig [] L0 (ECon Zero Zero [] [] [] [] []) (TCon Zero)
        dZ = LTyCon LHere LHere LKArgsNil LSlotsNil
        dSZ :: LogicalHasType PassC1Sig [] L0 (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]) (TCon Zero)
        dSZ = LTyCon LHere (LThere LHere) LKArgsNil (LSlotsField (KCon LHere) dZ LSlotsNil)
     in case wfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] of
            Nothing -> False
            Just ws -> case checkLogicalSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] of
                Nothing -> False
                Just ls -> case inferLeastRoles [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] ws of
                    HasLeastRoles rt lr -> case firstOrder [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] rt foFuel (skel0 [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] rt (TCon Zero)) of
                        Nothing -> False
                        Just foNat ->
                            case openEraseSoundPassC1FixFree
                                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]]
                                rt
                                ws
                                ls
                                lr
                                [ETerm (TCon Zero)]
                                (ECase TMultMany (ECon (Succ (Succ Zero)) Zero [] [] [] [] []) (TCon Zero) [ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero]])
                                (TCon Zero)
                                Refl
                                dOpenCase of
                                OpenPassC1ObsOk _ pe runClosed ->
                                    let okPe = isPECaseProof pe
                                        okAtZ = mkNatRelSub [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] rt (ECon Zero Zero [] [] [] [] []) ws ls lr Refl dZ $ \rZ rsZ ->
                                            case runClosed
                                                (SLCons (RANom (CoRefl TMatchability)) (ECon Zero Zero [] [] [] [] []) SLNil)
                                                [rZ]
                                                rsZ
                                                foNat of
                                                ObservedR o so ro -> eqObs (sObs zObs) o && sobsCount so > 0 && robsCount ro == 0
                                        okAtSZ = mkNatRelSub [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]], MkDecl [KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))] [MkCon [SField TMultMany (TVar Zero)]], MkDecl [] [MkCon []]] rt (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]) ws ls lr Refl dSZ $ \rSZ rsSZ ->
                                            case runClosed
                                                (SLCons (RANom (CoRefl TMatchability)) (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]) SLNil)
                                                [rSZ]
                                                rsSZ
                                                foNat of
                                                ObservedR o so ro -> eqObs (sObs (sObs zObs)) o && sobsCount so > 0 && robsCount ro == 0
                                     in okPe && okAtZ && okAtSZ

-- ---------------------------------------------------------------------------
-- 3. KindSubstTrial tests (Slice 13d)
-- ---------------------------------------------------------------------------

-- | Type synonym for the dummy evidence argument used in 'testKindSubstTrial'.
type DummyRA = RANom (CoRefl TMatchability)

-- | Type synonym for the single-entry closed substitution @[TMultiplicity / 0]@.
type CloseMultSL = SLCons DummyRA (ETy TMultiplicity) SLNil

-- | Verify Slice 13d kind weakening, 'KernelSubOk' substitution, and single-entry 'VecSubstOk' round trip.
testKindSubstTrial :: Bool
testKindSubstTrial =
    let wfK :: WfKind [] [EType KType] (KVal (TVar Zero))
        wfK = WfKTy (KRepBoxed KLevVal) (KVarT EHere WKHeadSort)
        hkVar :: HasKind [] [EType KType] (TVar Zero) KType
        hkVar = KVarT EHere WKHeadSort
        woStep :: WkOk (WkStep WkId) [EType KType, EType KType] [EType KType]
        woStep = WkOkStep (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) WkOkId
        weStep :: WkExt (WkStep WkId) [EType KType, EType KType] [EType KType]
        weStep = ExtStep (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))) ExtId
        wfWkOk :: WfKind [] [EType KType, EType KType] (KVal (TVar (Succ Zero)))
        wfWkOk = kernelWfKindWkOk [] (WkStep WkId) [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero)) woStep wfK
        hkWkOk :: HasKind [] [EType KType, EType KType] (TVar (Succ Zero)) KType
        hkWkOk = kernelHasKindWkOk [] (WkStep WkId) [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (TVar Zero) woStep hkVar
        wfWkExt :: WfKind [] [EType KType, EType KType] (KVal (TVar (Succ Zero)))
        wfWkExt = kernelWfKindWkExt [] (WkStep WkId) [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero)) weStep wfK
        hkWkExt :: HasKind [] [EType KType, EType KType] (TVar (Succ Zero)) KType
        hkWkExt = kernelHasKindWkExt [] (WkStep WkId) [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))), EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))] (TVar Zero) weStep hkVar
        ksoClose :: KernelSubOk [] [] CloseMultSL [EType KType]
        ksoClose = KSOCons KSONil (HitType (Is TMultiplicity) KMultiplicity)
        soClose :: SubOk [] [] CloseMultSL [EType KType]
        soClose = SOCons SONil (HitType (Is TMultiplicity) KMultiplicity) (LTHType (Is TMultiplicity) Refl LKMultiplicity)
        ksoFromSub :: KernelSubOk [] [] CloseMultSL [EType KType]
        ksoFromSub =
            subOkToKernel
                []
                []
                (SLCons (RANom (CoRefl TMatchability)) (ETy TMultiplicity) SLNil)
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                soClose
        wfSub0 :: WfKind [] [] (KVal TMultiplicity)
        wfSub0 =
            kernelWfKindSubOk0
                []
                []
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                (SLCons (RANom (CoRefl TMatchability)) (ETy TMultiplicity) SLNil)
                (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar Zero))
                ksoClose
                wfK
        hkSub0 :: HasKind [] [] TMultiplicity KType
        hkSub0 =
            kernelHasKindSubOk0
                []
                []
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                (SLCons (RANom (CoRefl TMatchability)) (ETy TMultiplicity) SLNil)
                (TVar Zero)
                ksoClose
                hkVar
        wfSubPre :: WfKind [] [EType KType] (KVal TMultiplicity)
        wfSubPre =
            kernelWfKindSubOk
                []
                []
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                (SLCons (RANom (CoRefl TMatchability)) (ETy TMultiplicity) SLNil)
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ Zero)))
                ksoFromSub
                wfWkOk
        hkSubPre :: HasKind [] [EType KType] TMultiplicity KType
        hkSubPre =
            kernelHasKindSubOk
                []
                []
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                (SLCons (RANom (CoRefl TMatchability)) (ETy TMultiplicity) SLNil)
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                (TVar (Succ Zero))
                ksoFromSub
                hkWkOk
        vs :: VecSubstOk [] [] [MkSubItem DummyRA (ETy TMultiplicity)] [EType KType]
        vs =
            kernelSubSingleToVec
                []
                (RANom (CoRefl TMatchability))
                (ETy TMultiplicity)
                (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))
                ksoClose
        ksoBack :: KernelSubOk [] [] CloseMultSL [EType KType]
        ksoBack =
            vecSingleToKernelSub
                []
                (RANom (CoRefl TMatchability))
                (ETy TMultiplicity)
                (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))))
                vs
        okLen =
            case ksubOkLen
                []
                []
                (SLCons (RANom (CoRefl TMatchability)) (ETy TMultiplicity) SLNil)
                [EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))))]
                ksoBack of
                Refl -> True
        okAct =
            case ( Refl :: actKindAt Zero Zero CloseMultSL (KVal (TVar Zero)) :~: KVal TMultiplicity
                 , Refl :: actTyAt Zero Zero CloseMultSL (TVar Zero) :~: TMultiplicity
                 , Refl :: actEAt Zero Zero CloseMultSL (EVar Zero) :~: ETy TMultiplicity
                 , Refl :: actRArgAt Zero Zero CloseMultSL (RANom (CoRefl (TVar Zero))) :~: RANom (CoRefl TMultiplicity)
                 ) of
                (Refl, Refl, Refl, Refl) -> True
     in okLen
            && okAct
            && ((wfWkOk, hkWkOk, wfWkExt, hkWkExt, wfSub0, hkSub0, wfSubPre, hkSubPre, vs, ksoBack) `seq` True)

-- | Runtime test suite for Slices 13b–13d.
kripkeSubstTests :: List (Tuple2 String Bool)
kripkeSubstTests =
    [ ("SubstCat: Wk category laws and wkRArgAt shift/composition", testWkCategory)
    , ("SubstCat: unconditional SubList associativity, weakening naturality, and CwF projection beta", testSubListCategory)
    , ("SubstCat: SubOk identity laws and functorial wkToSL / wkToSubOk / wkToSubLogTerms embedding", testWkToSLFunctor)
    , ("Open.ErasePassC1: checkFixFree accepts fix-free proof-case terms and rejects EFix", testCheckFixFree)
    , ("Open.ErasePassC1: zero-C1Mismatch closed Pass C1 soundness (proof-case 0 runtime steps, retained case, beta, Level 1)", testErasePassC1Closed)
    , ("Open.ErasePassC1: open Pass C1 erasure soundness (erases once, 0 runtime steps at Z and S Z)", testErasePassC1Open)
    , ("KindSubstTrial: Slice 13d WkOk/WkExt/KernelSubOk kind preservation and VecSubst single-entry round trip", testKindSubstTrial)
    ]

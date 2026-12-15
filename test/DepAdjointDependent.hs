{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Verification suite for adjoint natural deduction
("Data.Logic.Adjoint.NatDed.Dependent") and mode-separated dependent types
("Data.Logic.Adjoint.DependentLNL.Dependent").
-}
module DepAdjointDependent (
    adjointDependentTests,
    main,
) where

import Data.Logic.Adjoint.DependentLNL.Dependent (
    CComp (..),
    CForm (..),
    CollapseContrast (..),
    DerivableU (..),
    HasTypeC (..),
    HasTypeU (..),
    KEnvSat (..),
    KInsert (..),
    KLookup (..),
    SemValU (..),
    StepC (..),
    UForm (..),
    UPrf (..),
    UTerm (..),
    VEnvSatAt (..),
    ValEnv (..),
    adjointCounitC,
    adjointUnitU,
    depBoolIdU,
    dneC,
    dneElimC,
    dneTypeC,
    dniC,
    etaCCReductionWitness,
    evalStepUPrf,
    evalUPrf,
    herbelinCollapseVsModeSeparation,
    modeSeparatedBoolDistinct,
    modeSeparatedConsistent,
    modeSeparatedNonDegenerate,
    shiftKHasTypeC,
    sigmaWitExampleU,
    soundC,
    soundU,
    stepCConversionSound,
    thunkedDNE,
    thunkedEtaCC,
 )
import Data.Logic.Adjoint.Herbelin.Dependent (
    DerivableCC (..),
    DerivableT (..),
    Env (..),
    HasTypeCC (..),
    HasTypeT (..),
 )
import Data.Logic.Adjoint.Mode.Dependent (
    AffHasRule (..),
    AffMode (..),
    CtxGe (..),
    CtxHasRule (..),
    LNLGe (..),
    LNLHasRule (..),
    LNLMode (..),
    ModeAnn (..),
    StructRule (..),
    affNoContr,
    laxModeTheory,
    lnlLinearNoContr,
    lnlLinearNoWeak,
    lnlModeTheory,
 )
import Data.Logic.Adjoint.NatDed.Dependent (
    Check,
    CtxIdx (..),
    CtxInsert (..),
    CtxMerge (..),
    EvalResult (..),
    HypIn (..),
    MergeSide (..),
    ND (..),
    NDKind (..),
    StepResult (..),
    Synth,
    checkIndependence,
    checkToSeq,
    checkToSeqCutFree,
    contractCheck,
    eraseCheck,
    evalCheckSteps,
    ndLaxJoin,
    ndLaxReturn,
    ndLinearId,
    ndLinearSwap,
    ndLnlBangDerelict,
    ndLnlBangDup,
    ndLnlBangIntro,
    ndSampleBetaRedex,
    ndSampleShiftRedex,
    nonContrMergeDisjoint,
    nonWeakCannotBeWeakened,
    nonWeakHypMustSelect,
    stepCheck,
    substCheck,
    varBranchCounts,
    verifToSeq,
    weakenCheck,
 )
import Data.Logic.Adjoint.Sequent.Dependent (
    Deriv (..),
    Form (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)
import System.Exit (exitFailure)

-- ---------------------------------------------------------------------------
-- Strict proof-tree size helpers (ensure witnesses are genuinely forced)
-- ---------------------------------------------------------------------------

derivSize ::
    forall {cf} {mode} {ge} {hasRule} {atom} {g} {c}.
    Deriv cf mode ge hasRule atom g c ->
    Int
derivSize DId = 1
derivSize (DExch _ d) = 1 + derivSize d
derivSize (DWeak _ _ d) = 1 + derivSize d
derivSize (DContr _ d) = 1 + derivSize d
derivSize (DCut _ d1 d2) = 1 + derivSize d1 + derivSize d2
derivSize DOneR = 1
derivSize (DOneL _ d) = 1 + derivSize d
derivSize (DTensorR d1 d2) = 1 + derivSize d1 + derivSize d2
derivSize (DTensorL d) = 1 + derivSize d
derivSize (DLolliR d) = 1 + derivSize d
derivSize (DLolliL d1 d2) = 1 + derivSize d1 + derivSize d2
derivSize (DWithR d1 d2) = 1 + derivSize d1 + derivSize d2
derivSize (DWithL1 d) = 1 + derivSize d
derivSize (DWithL2 d) = 1 + derivSize d
derivSize (DPlusR1 d) = 1 + derivSize d
derivSize (DPlusR2 d) = 1 + derivSize d
derivSize (DPlusL d1 d2) = 1 + derivSize d1 + derivSize d2
derivSize (DTopR _) = 1
derivSize (DZeroL _ _) = 1
derivSize (DUpR _ _ d) = 1 + derivSize d
derivSize (DUpL _ d) = 1 + derivSize d
derivSize (DDownR _ d) = 1 + derivSize d
derivSize (DDownL _ _ d) = 1 + derivSize d

ctxGeSize :: forall {ge} {m} {g}. CtxGe ge m g -> Int
ctxGeSize CtxGeNil = 1
ctxGeSize (CtxGeCons _ rest) = 1 + ctxGeSize rest

checkSize ::
    forall {nk} {mode} {ge} {hasRule} {atom} {g} {c}.
    Check nk mode ge hasRule atom g c ->
    Int
checkSize (ChkSynAtom s) = 1 + synthSize s
checkSize (ChkSyn _ s) = 1 + synthSize s
checkSize (ChkLam e) = 1 + checkSize e
checkSize (ChkWith e1 e2) = 1 + checkSize e1 + checkSize e2
checkSize (ChkTop _) = 1
checkSize (ChkSusp _ _ e) = 1 + checkSize e
checkSize (ChkPair _ e1 e2) = 1 + checkSize e1 + checkSize e2
checkSize (ChkMatchPair _ s _ e) = 1 + synthSize s + checkSize e
checkSize (ChkUnit _ _) = 1
checkSize (ChkMatchUnit _ s _ e) = 1 + synthSize s + checkSize e
checkSize (ChkInl e) = 1 + checkSize e
checkSize (ChkInr e) = 1 + checkSize e
checkSize (ChkMatchPlus _ s _ e1 e2) = 1 + synthSize s + checkSize e1 + checkSize e2
checkSize (ChkAbort _ s _ _) = 1 + synthSize s
checkSize (ChkDown _ _ _ _ e) = 1 + checkSize e
checkSize (ChkMatchDown _ s _ _ e) = 1 + synthSize s + checkSize e

synthSize ::
    forall {nk} {mode} {ge} {hasRule} {atom} {g} {c}.
    Synth nk mode ge hasRule atom g c ->
    Int
synthSize (SynVar _) = 1
synthSize (SynAnn _ e) = 1 + checkSize e
synthSize (SynApp _ s e) = 1 + synthSize s + checkSize e
synthSize (SynFst s) = 1 + synthSize s
synthSize (SynSnd s) = 1 + synthSize s
synthSize (SynForce _ _ _ _ s) = 1 + synthSize s

hasTypeCCSize :: forall {g} {p} {a}. HasTypeCC g p a -> Int
hasTypeCCSize (HCPair d) = 1 + hasTypeCCSize d
hasTypeCCSize (HCPrf d) = 1 + hasTypeCCSize d
hasTypeCCSize (HCRefl _) = 1
hasTypeCCSize (HCSubst d1 d2) = 1 + hasTypeCCSize d1 + hasTypeCCSize d2
hasTypeCCSize (HCCc d) = 1 + hasTypeCCSize d
hasTypeCCSize (HCTh _ d) = 1 + hasTypeCCSize d

hasTypeTSize :: forall {ef} {g} {p} {a}. HasTypeT ef g p a -> Int
hasTypeTSize (HTPair _ d) = 1 + hasTypeTSize d
hasTypeTSize (HTPrf _ d) = 1 + hasTypeTSize d
hasTypeTSize (HTRefl _ _) = 1
hasTypeTSize (HTSubst _ _ _ d1 d2) = 1 + hasTypeTSize d1 + hasTypeTSize d2
hasTypeTSize (HTCc d) = 1 + hasTypeTSize d
hasTypeTSize (HTTh _ d) = 1 + hasTypeTSize d

eqSize :: forall {a} {x :: a} {y :: a}. (x :~: y) -> Int
eqSize Refl = 1

-- ---------------------------------------------------------------------------
-- 1. Adjoint Natural Deduction (FSCD 2024) tests
-- ---------------------------------------------------------------------------

n1, n2, n5, n10 :: Nat
n1 = Succ Zero
n2 = Succ n1
n5 = Succ (Succ (Succ n2))
n10 = Succ (Succ (Succ (Succ (Succ n5))))

natDedTests :: [(String, Bool)]
natDedTests =
    [
        ( "NatDed independence across LNL and Lax derivations"
        , ctxGeSize (checkIndependence lnlModeTheory (ndLinearId @Nat @Zero)) > 0
            && ctxGeSize (checkIndependence lnlModeTheory (ndLinearSwap @Nat @Zero @n1)) > 0
            && ctxGeSize (checkIndependence lnlModeTheory (ndLnlBangDup @Nat @Zero)) > 0
            && ctxGeSize (checkIndependence laxModeTheory (ndLaxReturn @Nat @Zero)) > 0
            && ctxGeSize (checkIndependence laxModeTheory (ndLaxJoin @Nat @Zero)) > 0
        )
    ,
        ( "NatDed weakening and contraction admissibility (Theorem 1)"
        , let baseUnit :: Check VerifOnly LNLMode LNLGe LNLHasRule Nat '[] (MkModeAnn ModeL (FOne ModeL))
              baseUnit = ChkUnit CtxHasRuleNil CtxGeNil
              weakened =
                weakenCheck
                    lnlModeTheory
                    (CMLeft CMNil)
                    (CtxHasRuleCons LNLWeakU CtxHasRuleNil)
                    (CtxGeCons LNLGeUL CtxGeNil)
                    baseUnit
              twoU :: Check VerifOnly LNLMode LNLGe LNLHasRule Nat '[MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL Zero)), MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL Zero))] (MkModeAnn ModeL (FTensor ModeL (FAtom ModeL Zero) (FAtom ModeL Zero)))
              twoU =
                ChkPair
                    (CMLeft (CMRight CMNil))
                    (ChkSynAtom (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
                    (ChkSynAtom (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
              contracted = contractCheck lnlModeTheory LNLContrU twoU
           in checkSize weakened > 0 && checkSize contracted > 0
        )
    ,
        ( "NatDed substitution admissibility with linear and contracted ModeU terms (Theorem 10)"
        , let body :: Check VerifOnly LNLMode LNLGe LNLHasRule Nat '[MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL Zero))] (MkModeAnn ModeL (FTensor ModeL (FAtom ModeL Zero) (FAtom ModeL Zero)))
              body =
                ChkPair
                    (CMBoth LNLContrU CMNil)
                    (ChkSynAtom (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
                    (ChkSynAtom (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
              arg :: Synth VerifOnly LNLMode LNLGe LNLHasRule Nat '[MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL Zero))] (MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL Zero)))
              arg = SynVar (HypHere CtxHasRuleNil CtxGeNil)
              subbed = substCheck lnlModeTheory arg CIHere (CMLeft CMNil) body
              bangClosed = ndLnlBangIntro (ChkUnit CtxHasRuleNil CtxGeNil :: Check VerifOnly LNLMode LNLGe LNLHasRule Nat '[] (MkModeAnn ModeL (FOne ModeL)))
           in checkSize subbed > 0 && checkSize bangClosed > 0
        )
    ,
        ( "NatDed verification-to-sequent translation (Theorems 13 & 14, CutFree)"
        , derivSize (verifToSeq lnlModeTheory (ndLinearId @Nat @Zero)) > 0
            && derivSize (verifToSeq lnlModeTheory (ndLinearSwap @Nat @Zero @n1)) > 0
            && derivSize (verifToSeq lnlModeTheory (ndLnlBangDerelict @Nat @Zero)) > 0
            && derivSize (verifToSeq lnlModeTheory (ndLnlBangDup @Nat @Zero)) > 0
            && derivSize (verifToSeq laxModeTheory (ndLaxReturn @Nat @Zero)) > 0
            && derivSize (verifToSeq laxModeTheory (ndLaxJoin @Nat @Zero)) > 0
        )
    ,
        ( "NatDed FullND translation with cut and cut-free elimination via cutAdmissible"
        , derivSize (checkToSeq lnlModeTheory (ndSampleBetaRedex @Nat)) > 0
            && derivSize (checkToSeqCutFree lnlModeTheory (ndSampleBetaRedex @Nat)) > 0
            && derivSize (checkToSeq lnlModeTheory (ndSampleShiftRedex @Nat)) > 0
            && derivSize (checkToSeqCutFree lnlModeTheory (ndSampleShiftRedex @Nat)) > 0
        )
    ,
        ( "NatDed CBV progress, subject reduction, and mode monotonicity (Theorems 15-17, 21)"
        , let step1Ok =
                case stepCheck lnlModeTheory (ndSampleBetaRedex @Nat) of
                    StepNext _ _ -> True
                    StepVal _ -> False
              evalBetaOk =
                case evalCheckSteps n10 lnlModeTheory (ndSampleBetaRedex @Nat) of
                    EvalDone (Succ _) VUnit -> True
                    _ -> False
              evalShiftOk =
                case evalCheckSteps n10 lnlModeTheory (ndSampleShiftRedex @Nat) of
                    EvalDone (Succ _) VUnit -> True
                    _ -> False
           in step1Ok && evalBetaOk && evalShiftOk
        )
    ,
        ( "NatDed static resource invariants: strict selection, no weakening, disjoint non-contraction"
        , let hypL :: HypIn LNLMode Nat LNLGe LNLHasRule '[MkModeAnn ModeL (FAtom ModeL Zero)] (MkModeAnn ModeL (FAtom ModeL Zero))
              hypL = HypHere CtxHasRuleNil CtxGeNil
              selEq = nonWeakHypMustSelect hypL IdxZ lnlLinearNoWeak
              _noWeakProof :: CtxHasRule LNLHasRule SRWeak '[MkModeAnn ModeL (FAtom ModeL Zero)] -> Void
              _noWeakProof w = nonWeakCannotBeWeakened w IdxZ lnlLinearNoWeak
              mergeL :: CtxMerge LNLMode Nat LNLHasRule '[MkModeAnn ModeL (FAtom ModeL Zero)] '[MkModeAnn ModeL (FAtom ModeL n1)] '[MkModeAnn ModeL (FAtom ModeL Zero), MkModeAnn ModeL (FAtom ModeL n1)]
              mergeL = CMLeft (CMRight CMNil)
              side0Ok =
                case nonContrMergeDisjoint mergeL IdxZ lnlLinearNoContr of
                    OnLeft IdxZ -> True
                    _ -> False
              side1Ok =
                case nonContrMergeDisjoint mergeL (IdxS IdxZ) lnlLinearNoContr of
                    OnRight IdxZ -> True
                    _ -> False
              mergeAff :: CtxMerge AffMode Nat AffHasRule '[MkModeAnn AffA (FAtom AffA Zero)] '[] '[MkModeAnn AffA (FAtom AffA Zero)]
              mergeAff = CMLeft CMNil
              affSideOk =
                case nonContrMergeDisjoint mergeAff IdxZ affNoContr of
                    OnLeft IdxZ -> True
                    _ -> False
           in eqSize selEq == 1 && side0Ok && side1Ok && affSideOk
        )
    ,
        ( "NatDed erased syntax branch counts: linear swap uses each var once, !P dup uses U var twice"
        , let swapBody :: Check VerifOnly LNLMode LNLGe LNLHasRule Nat '[MkModeAnn ModeL (FAtom ModeL Zero), MkModeAnn ModeL (FAtom ModeL n1)] (MkModeAnn ModeL (FTensor ModeL (FAtom ModeL n1) (FAtom ModeL Zero)))
              swapBody =
                ChkPair
                    (CMRight (CMLeft CMNil))
                    (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
                    (ChkSynAtom (SynVar (HypHere CtxHasRuleNil CtxGeNil)))
              dupBody :: Check VerifOnly LNLMode LNLGe LNLHasRule Nat '[MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL Zero))] (MkModeAnn ModeL (FTensor ModeL (FAtom ModeL Zero) (FAtom ModeL Zero)))
              dupBody =
                ChkPair
                    (CMBoth LNLContrU CMNil)
                    (ChkSynAtom (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
                    (ChkSynAtom (SynForce (CMRight CMNil) CtxHasRuleNil CtxGeNil LNLGeUL (SynVar (HypHere CtxHasRuleNil CtxGeNil))))
              rawSwap = eraseCheck swapBody
              rawDupBody = eraseCheck dupBody
              rawDup = eraseCheck (ndLnlBangDup @Nat @Zero)
              rawDer = eraseCheck (ndLnlBangDerelict @Nat @Zero)
           in varBranchCounts Zero rawSwap == [n1]
                && varBranchCounts n1 rawSwap == [n1]
                && varBranchCounts Zero rawDupBody == [n2]
                && varBranchCounts Zero rawDup == [n1]
                && varBranchCounts Zero rawDer == [n1]
        )
    ]

-- ---------------------------------------------------------------------------
-- 2. Mode-Separated Dependent Types (DependentLNL / Fire Triangle) tests
-- ---------------------------------------------------------------------------

-- | Build a mode-@C@ application forcing 'thunkedDNE' on a double-negated Boolean.
runDneOnBool :: Bool -> Bool
runDneOnBool b =
    let comp =
            HTCApp
                (UFG (CFNeg (CFNeg CFDom)))
                (UPThunk (CDNI (CRetDom (UBool b))))
                (HTCForce (UPThunk (CLam (CCallCC (CApplyNeg (CForce (UPVar Zero)) (CRefute Zero))))) (thunkedDNE CFDom))
                (HTUThunk (dniC (HTCRetDom (UBool b))))
     in soundC @Bool [] [] comp (EnvInit Zero) ValEnvNil VESNil KESNil (\x -> x)

dependentLnlTests :: [(String, Bool)]
dependentLnlTests =
    [
        ( "DependentLNL mode U: dependent Bool elimination (depBoolIdU) and strong Sigma (sigmaWitExampleU)"
        , let semPi = soundU @() [] depBoolIdU (EnvInit Zero) ValEnvNil VESNil
              semSig = soundU @() [] sigmaWitExampleU (EnvInit Zero) ValEnvNil VESNil
              witVal = evalUPrf (EnvInit Zero) ValEnvNil (UPPair (UBool True) (UPRefl (UBool True)))
           in case semPi of
                (Refl, Refl) ->
                    case semSig of
                        Refl -> witVal == SVPair True SVUnit
        )
    ,
        ( "DependentLNL adjoint shifts F -| G: unit, counit, beta_G, beta_F, and beta_Dom in CPS"
        , let uUnit = adjointUnitU UFTop
              cCounit = adjointCounitC CFDom
              betaGOk k =
                soundC @Bool [] [] (HTCForce (UPThunk (CRetDom (UBool True))) (HTUThunk (HTCRetDom (UBool True)))) (EnvInit Zero) ValEnvNil VESNil KESNil k
                    == soundC @Bool [] [] (HTCRetDom (UBool True)) (EnvInit Zero) ValEnvNil VESNil KESNil k
              betaFOk k =
                soundC @Bool [] [] (HTCLet UFTop CFDom (HTCReturn UFTop UPUnit HTUUnit) (HTCRetDom (UBool True))) (EnvInit Zero) ValEnvNil VESNil KESNil k
                    == soundC @Bool [] [] (HTCRetDom (UBool True)) (EnvInit Zero) ValEnvNil VESNil KESNil k
              betaDomOk k =
                soundC @Bool [] [] (HTCLetDom CFDom (HTCRetDom (UBool False)) (HTCRetDom (UVar Zero))) (EnvInit Zero) ValEnvNil VESNil KESNil k
                    == soundC @Bool [] [] (HTCRetDom (UBool False)) (EnvInit Zero) ValEnvNil VESNil KESNil k
              eqBetaGConv = stepCConversionSound (EnvInit Zero) ValEnvNil (SCBetaG :: StepC (CForce (UPThunk (CRetDom (UBool True)))) (CRetDom (UBool True)))
              eqBetaFConv = stepCConversionSound (EnvInit Zero) ValEnvNil (SCBetaF :: StepC (CLet (CReturn UPUnit) (CRetDom (UBool True))) (CRetDom (UBool True)))
              counitRes =
                soundC
                    @Bool
                    []
                    []
                    (HTCApp (UFG CFDom) (UPThunk (CRetDom (UBool True))) cCounit (HTUThunk (HTCRetDom (UBool True))))
                    (EnvInit Zero)
                    ValEnvNil
                    VESNil
                    KESNil
                    (\x -> x)
           in betaGOk (\x -> x)
                && betaGOk not
                && betaFOk (\x -> x)
                && betaFOk not
                && betaDomOk (\x -> x)
                && betaDomOk not
                && eqSize eqBetaGConv == 1
                && eqSize eqBetaFConv == 1
                && evalUPrf (EnvInit Zero) (ValEnvCons SVUnit ValEnvNil) (UPThunk (CReturn (UPVar Zero))) == SVThunk
                && soundU @Bool [UFTop] uUnit (EnvInit Zero) (ValEnvCons SVUnit ValEnvNil) (VESCons () VESNil) (\_ -> True)
                && counitRes
        )
    ,
        ( "DependentLNL mode C classical control: DNE (dneC / dneElimC / thunkedDNE) computes in CPS"
        , let elimTrue =
                soundC
                    @Bool
                    []
                    []
                    (dneElimC CFDom (dniC (HTCRetDom (UBool True))))
                    (EnvInit Zero)
                    ValEnvNil
                    VESNil
                    KESNil
                    (\x -> x)
              elimFalse =
                soundC
                    @Bool
                    []
                    []
                    (dneElimC CFDom (dniC (HTCRetDom (UBool False))))
                    (EnvInit Zero)
                    ValEnvNil
                    VESNil
                    KESNil
                    (\x -> x)
              dneDirect =
                soundC
                    @Bool
                    []
                    []
                    (HTCApp (UFG (CFNeg (CFNeg CFDom))) (UPThunk (CDNI (CRetDom (UBool True)))) (dneC CFDom) (HTUThunk (dniC (HTCRetDom (UBool True)))))
                    (EnvInit Zero)
                    ValEnvNil
                    VESNil
                    KESNil
                    (\x -> x)
              _dneTy :: CForm
              _dneTy = dneTypeC CFDom
           in elimTrue && (not elimFalse) && dneDirect && runDneOnBool True && not (runDneOnBool False)
        )
    ,
        ( "DependentLNL eta_cc and zeta_let/zeta_throw active in CPS and mode-U conversion"
        , let eqConvEta = evalStepUPrf (EnvInit Zero) ValEnvNil etaCCReductionWitness
              eqConvZetaLet =
                stepCConversionSound
                    (EnvInit Zero)
                    ValEnvNil
                    (SCZetaLet :: StepC (CLet (CCallCC (CReturn UPUnit)) (CRetDom (UBool True))) (CCallCC (CLet (CReturn UPUnit) (CRetDom (UBool True)))))
              etaRetOk k =
                soundC @Bool [] [] (HTCCallCC (CFF UFTop) (shiftKHasTypeC KIHere (HTCReturn UFTop UPUnit HTUUnit))) (EnvInit Zero) ValEnvNil VESNil KESNil k
                    == soundC @Bool [] [] (HTCReturn UFTop UPUnit HTUUnit) (EnvInit Zero) ValEnvNil VESNil KESNil k
              etaForceOk k =
                soundC @Bool [] [] (HTCCallCC CFDom (shiftKHasTypeC KIHere (HTCForce (UPThunk (CCallCC (CRetDom (UBool False)))) thunkedEtaCC))) (EnvInit Zero) ValEnvNil VESNil KESNil k
                    == soundC @Bool [] [] (HTCForce (UPThunk (CCallCC (CRetDom (UBool False)))) thunkedEtaCC) (EnvInit Zero) ValEnvNil VESNil KESNil k
              zetaThrowOk k =
                soundC @Bool [] [CFDom] (HTCLet UFTop CFDom (HTCThrow KLZero (HTCRetDom (UBool True)) :: HasTypeC '[] '[CFDom] (CThrow Zero (CRetDom (UBool True))) (CFF UFTop)) (HTCRetDom (UBool False))) (EnvInit Zero) ValEnvNil VESNil (KESCons (\x -> x) KESNil) k
                    == soundC @Bool [] [CFDom] (HTCThrow KLZero (HTCRetDom (UBool True)) :: HasTypeC '[] '[CFDom] (CThrow Zero (CRetDom (UBool True))) CFDom) (EnvInit Zero) ValEnvNil VESNil (KESCons (\x -> x) KESNil) k
              zetaLetOk k =
                soundC @Bool [] [] (HTCLet UFTop CFDom (HTCCallCC (CFF UFTop) (HTCThrow KLZero (HTCReturn UFTop UPUnit HTUUnit))) (HTCRetDom (UBool True))) (EnvInit Zero) ValEnvNil VESNil KESNil k
                    == soundC @Bool [] [] (HTCLet UFTop CFDom (HTCReturn UFTop UPUnit HTUUnit) (HTCRetDom (UBool True))) (EnvInit Zero) ValEnvNil VESNil KESNil k
              etaVal =
                soundC
                    @Bool
                    []
                    []
                    (HTCForce (UPThunk (CCallCC (CRetDom (UBool False)))) thunkedEtaCC)
                    (EnvInit Zero)
                    ValEnvNil
                    VESNil
                    KESNil
                    (\x -> x)
           in eqSize eqConvEta == 1
                && eqSize eqConvZetaLet == 1
                && etaRetOk (\_ -> True)
                && etaRetOk (\_ -> False)
                && etaForceOk (\x -> x)
                && etaForceOk not
                && zetaThrowOk (\x -> x)
                && zetaThrowOk not
                && zetaLetOk (\x -> x)
                && zetaLetOk not
                && not etaVal
        )
    ,
        ( "DependentLNL core theorem: modeSeparatedNonDegenerate, Bool distinctness, and consistency"
        , let _nonDeg01 :: DerivableU '[] (UFEq (UVar Zero) (UVar n1)) -> Void
              _nonDeg01 = modeSeparatedNonDegenerate Zero n1 Refl
              _nonDeg25 :: DerivableU '[] (UFEq (UVar n2) (UVar n5)) -> Void
              _nonDeg25 = modeSeparatedNonDegenerate n2 n5 Refl
              _boolDistinct :: DerivableU '[] (UFEq (UBool True) (UBool False)) -> Void
              _boolDistinct = modeSeparatedBoolDistinct
              _consistent :: DerivableU '[] UFBot -> Void
              _consistent = modeSeparatedConsistent
           in True
        )
    ,
        ( "Direct contrast: Herbelin (2005) single-mode collapse vs two-mode non-degeneracy"
        , case herbelinCollapseVsModeSeparation Zero n1 Refl of
            MkCollapseContrast (MkDerivableCC hcc01) (MkDerivableT ht01) _block01 ->
                case herbelinCollapseVsModeSeparation n2 n5 Refl of
                    MkCollapseContrast (MkDerivableCC hcc25) (MkDerivableT ht25) _block25 ->
                        hasTypeCCSize hcc01 > 0
                            && hasTypeTSize ht01 > 0
                            && hasTypeCCSize hcc25 > 0
                            && hasTypeTSize ht25 > 0
        )
    ]

-- | All adjoint natural deduction and mode-separated dependent type tests.
adjointDependentTests :: [(String, Bool)]
adjointDependentTests = natDedTests ++ dependentLnlTests

main :: IO ()
main = do
    results <-
        mapM
            ( \(label, ok) -> do
                putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
                pure ok
            )
            adjointDependentTests
    if and results
        then putStrLn ("Adjoint dependent suite: " ++ show (length results) ++ "/" ++ show (length results) ++ " passed.")
        else exitFailure

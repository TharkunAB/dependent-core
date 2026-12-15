{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Verification suite for predicative universe-level stratification
("Data.Logic.Adjoint.Level.Dependent") and the 4-mode non-computable adjoint
lattice with classical choice soundness
("Data.Logic.Adjoint.NonComputable.Dependent").
-}
module DepAdjointLevelNC (
    adjointLevelNCTests,
    main,
) where

import Control.Monad (unless)
import Data.Logic.Adjoint.Dual.Dependent (
    AllHypBelow (..),
    Compat (..),
    CtxCompat (..),
    DualModeTheory (..),
    WfSeq (..),
    homPreservesCompat,
    lemma92ForcedShape,
 )
import Data.Logic.Adjoint.HOL.Dependent (
    ClassicalProp (..),
    HOLGe (..),
    HOLMode (..),
    holDual (..),
 )
import Data.Logic.Adjoint.Level.Dependent (
    CanonicalNF (..),
    DecLevelEq (..),
    DecLevelLe (..),
    LevelEnv (..),
    LevelExpr (..),
    LevelLe (..),
    ModePCode (..),
    SemLevelLe,
    SomeStratified (..),
    StratCode (..),
    StratifiedAt (..),
    ULiftBox (..),
    categoryCode,
    checkModePBoundary,
    decLevelEq,
    decLevelLe,
    evalLevel (..),
    evalNF (..),
    evalNormLevel,
    haskCatCode,
    haskCatLevelEq,
    hookHoweStrongSigmaLifted,
    levelGapNoCompat,
    levelLeCompleteNF,
    levelLeNotUpSelf,
    levelLeSound,
    nfLeAntisym,
    nfLeToLevelLe,
    noDynCrossing,
    noHookHoweSigmaInSameUniv,
    noHurkensCrossing,
    noPolyBoxCrossing,
    normLevel (..),
    normLevelCanonical,
    normMaxAbsorbUp,
    normMaxAssoc,
    normMaxComm,
    normMaxIdem,
    normMaxUpDist,
    normMaxZeroL,
    promoteModeP,
    propTriposCode,
    propTriposLevelEq,
    semLevelLeNotUpSelf,
    uliftIsoFrom,
    uliftIsoTo,
    uliftZeroLevelEq,
 )
import Data.Logic.Adjoint.Mode.Dependent (ModeAnn (..), ModeTheory (..))
import Data.Logic.Adjoint.NonComputable.Dependent (
    ChoiceOracle (..),
    ClEnv (..),
    Elem (..),
    ExecFlag (..),
    ExecMode (..),
    FullMode (..),
    FullModeGe (..),
    NCDualGe (..),
    NCDualMode (..),
    NCSemProp (..),
    NCTerm (..),
    NCTy (..),
    PureLogTerm (..),
    SoundFlag (..),
    TotalMode (..),
    TotalValMode (..),
    ValEmbedGe (..),
    evalLogical,
    evalNCClassical,
    extractFalseEq,
    extractLogical (..),
    extractTrueEq,
    extractTrueNeFalse,
    fullIntEnvTheory,
    fullModeExec,
    fullModeGePreservesExec,
    fullModeGePreservesTotal,
    fullModeSound,
    fullModeTheory,
    holToNCDual (..),
    holToNCDualHom,
    logicalBoolCanonicity,
    logicalConsistent,
    logicalTrueNeFalse,
    ncCallLogicalNotInNC,
    ncChooseFamily,
    ncChooseOr,
    ncDecBool,
    ncDual (..),
    ncDualCBothWeak,
    ncDualCNotValue,
    ncDualDef97GIndexC,
    ncDualDef97VIndexC,
    ncDualErase (..),
    ncDualEraseHom,
    ncDualEraseIdem,
    ncDualForget (..),
    ncDualForgetAfterErase,
    ncDualForgetAfterHol,
    ncDualForgetHom,
    ncDualGIncompatC,
    ncDualHypDG,
    ncDualHypDV,
    ncDualModeTheory,
    ncDualNotCGeG,
    ncDualNotCGeV,
    ncDualNotGGeV,
    ncDualVIncompatC,
    ncDualVIncompatG,
    ncDualValueG,
    ncDualValueV,
    ncHilbertEpsilon,
    ncLogicalNot,
    ncPropDecidable,
    ncSemChoiceBool (..),
    ncSemChoiceFalse,
    ncSemChoiceTrue,
    ncSemHilbertEps (..),
    ncSemHilbertEpsFallback,
    ncSemHilbertEpsHit,
    ncSemLEM,
    ncSemNeg (..),
    ncSemOr (..),
    ncSemPredFalse (..),
    ncSemPredIsTrue (..),
    nonComputableConsistentDirect,
    nonComputableSetConsistent,
    nonComputableSetTrueNeFalse,
    nonComputableTrueNeFalseDirect,
    propConsistentDirect,
    propSetConsistent,
    propTrueNeFalseDirect,
    setModelDecUnitElim,
    setModelDecVoidElim,
    transLogicalToNonComputable,
    transLogicalToProgrammatic,
    transLogicalToProp,
    transNonComputableToProp,
    transPropToNonComputable,
    valEmbedToFullGe,
    valEmbedTrans,
    valWallNCToL,
    valWallNCToP,
    valWallPToL,
    valWallPToNC,
    wallErasedNeverRunnable,
    wallNCToL,
    wallNCToP,
    wallPToL,
    wallPToNC,
    wallPToProp,
    wallPartialNeverTotal,
    wallPropNeverRunnable,
    wallPropToL,
    wallPropToP,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.Tuple (Tuple2, Unit)
import GHC.Types (List)
import System.Exit (exitFailure)

-- | Compile-time and runtime checks for the predicative universe-level semilattice and ACUI normal forms.
testLevelSemilatticeAndACUI :: Bool
testLevelSemilatticeAndACUI =
    let eqIdem = normMaxIdem (LVar Zero) :: normLevel (LMax (LVar Zero) (LVar Zero)) :~: normLevel (LVar Zero)
        eqComm = normMaxComm (LVar Zero) (LVar (Succ Zero)) :: normLevel (LMax (LVar Zero) (LVar (Succ Zero))) :~: normLevel (LMax (LVar (Succ Zero)) (LVar Zero))
        eqAssoc = normMaxAssoc (LVar Zero) (LVar (Succ Zero)) (LVar (Succ (Succ Zero)))
        eqZeroL = normMaxZeroL (LVar Zero) :: normLevel (LMax L0 (LVar Zero)) :~: normLevel (LVar Zero)
        eqUpDist = normMaxUpDist (LVar Zero) (LVar (Succ Zero))
        eqAbsorb = normMaxAbsorbUp (LVar Zero) :: normLevel (LMax (LVar Zero) (LUp (LVar Zero))) :~: normLevel (LUp (LVar Zero))
        evalEq =
            evalNormLevel
                (EnvCons (Succ Zero) (EnvCons (Succ (Succ Zero)) EnvZero))
                (LMax (LUp (LVar Zero)) (LMax (LVar (Succ Zero)) (LUp L0))) ::
                evalNF
                    (EnvCons (Succ Zero) (EnvCons (Succ (Succ Zero)) EnvZero))
                    (normLevel (LMax (LUp (LVar Zero)) (LMax (LVar (Succ Zero)) (LUp L0))))
                    :~: evalLevel
                            (EnvCons (Succ Zero) (EnvCons (Succ (Succ Zero)) EnvZero))
                            (LMax (LUp (LVar Zero)) (LMax (LVar (Succ Zero)) (LUp L0)))
        canon = normLevelCanonical (LMax (LUp (LVar Zero)) (LMax (LVar (Succ Zero)) (LUp L0)))
        leYes = decLevelLe (LVar Zero) (LMax (LVar (Succ Zero)) (LUp (LVar Zero)))
        leNo = decLevelLe (LUp (LVar Zero)) (LVar Zero)
        eqYes = decLevelEq (LMax (LVar Zero) (LUp L0)) (LMax (LUp L0) (LVar Zero))
        eqNo = decLevelEq (LUp (LVar Zero)) (LVar Zero)
        _notUpSelf = levelLeNotUpSelf (LVar Zero) :: LevelLe (LUp (LVar Zero)) (LVar Zero) -> Void
        _notSemUpSelf :: SemLevelLe (LUp (LVar Zero)) (LVar Zero) -> Void
        _notSemUpSelf = semLevelLeNotUpSelf (LVar Zero)
        _prop926Gap = levelGapNoCompat ncDualModeTheory NCG ncDualNotGGeV :: Compat NCDualGe ncDual (ncDual NCG) NCV -> Void
        synProof = LLTrans (LUp (LVar Zero)) LLUp LLMaxR :: LevelLe (LVar Zero) (LMax (LVar (Succ Zero)) (LUp (LVar Zero)))
        nfRoundTrip = levelLeCompleteNF (LVar Zero) (LMax (LVar (Succ Zero)) (LUp (LVar Zero))) (levelLeSound (LVar Zero) (LMax (LVar (Succ Zero)) (LUp (LVar Zero))) synProof)
        _synRoundTrip = nfLeToLevelLe (LVar Zero) (LMax (LVar (Succ Zero)) (LUp (LVar Zero))) nfRoundTrip
        nfSelfEq =
            nfLeAntisym
                (normLevel (LVar Zero))
                (normLevel (LVar Zero))
                (normLevelCanonical (LVar Zero))
                (normLevelCanonical (LVar Zero))
                (levelLeCompleteNF (LVar Zero) (LVar Zero) (levelLeSound (LVar Zero) (LVar Zero) LLRefl))
                (levelLeCompleteNF (LVar Zero) (LVar Zero) (levelLeSound (LVar Zero) (LVar Zero) LLRefl))
     in case (eqIdem, eqComm, eqAssoc, eqZeroL, eqUpDist, eqAbsorb, evalEq, nfSelfEq) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case (canon, leYes, leNo, eqYes, eqNo) of
                    (MkCanonicalNF _ _, DecLevelLeYes _ _, DecLevelLeNo _ _, DecLevelEqYes _ _ _, DecLevelEqNo _) -> True
                    _ -> False

-- | Compile-time and runtime checks for stratified Tarski universes, Hook-Howe Sigma, ULift, and ModeP boundary.
testStratifiedUniverseAndBoundary :: Bool
testStratifiedUniverseAndBoundary =
    let ulZeroEq = uliftZeroLevelEq (LVar Zero) :: normLevel (LMax L0 (LVar Zero)) :~: normLevel (LVar Zero)
        haskEq = haskCatLevelEq (LVar Zero) :: normLevel (LMax (LUp (LUp (LVar Zero))) (LUp (LVar Zero))) :~: normLevel (LUp (LUp (LVar Zero)))
        tripEq = propTriposLevelEq (LVar Zero) :: normLevel (LMax (LMax L0 (LVar Zero)) (LUp (LVar Zero))) :~: normLevel (LUp (LVar Zero))
        _cat = categoryCode (LVar Zero) (LVar (Succ Zero))
        _hask = haskCatCode (LVar Zero)
        _trip = propTriposCode (LVar Zero)
        _hhLifted = hookHoweStrongSigmaLifted @L0 @(LVar Zero)
        _hhBlocked = noHookHoweSigmaInSameUniv (LVar Zero) (LVar (Succ Zero)) :: LevelLe (LMax (LUp (LVar Zero)) (LVar (Succ Zero))) (LVar Zero) -> Void
        boxed :: ULiftBox Bool
        boxed = uliftIsoTo True
        unboxed = uliftIsoFrom boxed
        okSmall = checkModePBoundary (MPArr MPBool (MPProd MPNat MPUnit))
        badDyn = checkModePBoundary MPDyn
        badPoly = checkModePBoundary MPPolyBox
        badHurkens = checkModePBoundary MPHurkens
        _noDyn = noDynCrossing :: StratifiedAt MPDyn L0 -> Void
        _noPoly = noPolyBoxCrossing :: StratifiedAt MPPolyBox L0 -> Void
        _noHurkens = noHurkensCrossing :: StratifiedAt MPHurkens L0 -> Void
        _ulCode = SCULift L0 (LVar Zero) SCProp
     in case (ulZeroEq, haskEq, tripEq) of
            (Refl, Refl, Refl) ->
                case (okSmall, badDyn, badPoly, badHurkens) of
                    (Just (MkSomeStratified _ sa), Nothing, Nothing, Nothing) ->
                        case promoteModeP sa of
                            SCPi SCBool (SCProd SCNat SCUnit) -> unboxed
                            _ -> False
                    _ -> False

-- | Compile-time and runtime checks for the 4-mode lattice, permitted transitions, and exact forbidden walls.
testFourModeLatticeAndWalls :: Bool
testFourModeLatticeAndWalls =
    let sL = fullModeSound MLogical
        sP = fullModeSound MProgrammatic
        sNC = fullModeSound MNonComputable
        sPr = fullModeSound MProp
        eL = fullModeExec MLogical
        eP = fullModeExec MProgrammatic
        eNC = fullModeExec MNonComputable
        ePr = fullModeExec MProp
        tLP = transLogicalToProgrammatic
        tLNC = transLogicalToNonComputable
        tLPr = transLogicalToProp
        tNCPr = transNonComputableToProp
        tPrNC = transPropToNonComputable
        tRound = mtTrans fullModeTheory tLNC (mtTrans fullModeTheory tNCPr tPrNC)
        _intEnv = fullIntEnvTheory
        _valTrans = valEmbedTrans VERefl VELToNC
        _valToFull = valEmbedToFullGe VELToP
        totBack = fullModeGePreservesTotal TMNonComputable tPrNC
        execBack = fullModeGePreservesExec EMProgrammatic tLP
        _wPL = wallPToL
        _wPNC = wallPToNC
        _wPPr = wallPToProp
        _wPartial = wallPartialNeverTotal
        _wNCL = wallNCToL
        _wNCP = wallNCToP
        _wPrL = wallPropToL
        _wPrP = wallPropToP
        _wErased = wallErasedNeverRunnable
        _wPropRun = wallPropNeverRunnable
        _vwPL = valWallPToL
        _vwPNC = valWallPToNC
        _vwNCL = valWallNCToL
        _vwNCP = valWallNCToP
     in (sL == TotalSound)
            && (sP == PartialGeneral)
            && (sNC == TotalSound)
            && (sPr == TotalSound)
            && (eL == Executable)
            && (eP == Executable)
            && (eNC == ErasedSpec)
            && (ePr == ErasedSpec)
            && case (tLP, tLNC, tLPr, tNCPr, tPrNC, tRound, totBack, execBack) of
                (FMGLToP, FMGLToNC, FMGLToProp, FMGNCToProp, FMGPropToNC, FMGLToNC, TMProp, EMLogical) -> True

-- | Compile-time and runtime checks for the 5-mode dual ghost-doubling theory and HOL homomorphisms.
testFiveModeDualHOLBridge :: Bool
testFiveModeDualHOLBridge =
    let eqV = dmtDualInv ncDualModeTheory NCV
        eqG = dmtDualInv ncDualModeTheory NCG
        eqC = dmtDualInv ncDualModeTheory NCC
        eqDG = dmtDualInv ncDualModeTheory NCDG
        eqDV = dmtDualInv ncDualModeTheory NCDV
        retV = ncDualForgetAfterHol HOLV :: ncDualForget (holToNCDual HOLV) :~: HOLV
        retC = ncDualForgetAfterHol HOLC :: ncDualForget (holToNCDual HOLC) :~: HOLC
        retD = ncDualForgetAfterHol HOLD :: ncDualForget (holToNCDual HOLD) :~: HOLD
        idemV = ncDualEraseIdem NCV :: ncDualErase (ncDualErase NCV) :~: ncDualErase NCV
        idemDV = ncDualEraseIdem NCDV :: ncDualErase (ncDualErase NCDV) :~: ncDualErase NCDV
        absV = ncDualForgetAfterErase NCV :: ncDualForget (ncDualErase NCV) :~: ncDualForget NCV
        absG = ncDualForgetAfterErase NCG :: ncDualForget (ncDualErase NCG) :~: ncDualForget NCG
        absC = ncDualForgetAfterErase NCC :: ncDualForget (ncDualErase NCC) :~: ncDualForget NCC
        wfV :: WfSeq (Compat NCDualGe ncDual) [MkModeAnn NCV Zero, MkModeAnn NCDV Zero]
        wfV = WfSeqCons (CtxCompatCons (MkCompat NCDRefl) CtxCompatNil) (WfSeqCons CtxCompatNil WfSeqNil)
        allHypV = lemma92ForcedShape ncDualModeTheory NCV ncDualValueV wfV
        wfG :: WfSeq (Compat NCDualGe ncDual) [MkModeAnn NCG Zero, MkModeAnn NCDG Zero]
        wfG = WfSeqCons (CtxCompatCons (MkCompat NCDRefl) CtxCompatNil) (WfSeqCons CtxCompatNil WfSeqNil)
        allHypG = lemma92ForcedShape ncDualModeTheory NCG ncDualValueG wfG
        cEmb = homPreservesCompat holToNCDualHom HOLV (MkCompat HOLGeRefl :: Compat HOLGe holDual HOLV HOLD)
        cErase = homPreservesCompat ncDualEraseHom NCV (MkCompat NCDRefl :: Compat NCDualGe ncDual NCV NCDV)
        cForget = homPreservesCompat ncDualForgetHom NCG (MkCompat NCDRefl :: Compat NCDualGe ncDual NCG NCDG)
        _hypDG = ncDualHypDG
        _hypDV = ncDualHypDV
        _cWeak = ncDualCBothWeak
        _cNoVal = ncDualCNotValue
        _notGV = ncDualNotGGeV
        _notCV = ncDualNotCGeV
        _notCG = ncDualNotCGeG
        _idxV = ncDualDef97VIndexC
        _idxG = ncDualDef97GIndexC
        _incVC = ncDualVIncompatC
        _incGC = ncDualGIncompatC
        _incVG = ncDualVIncompatG
     in case (eqV, eqG, eqC, eqDG, eqDV, retV, retC, retD, idemV, idemDV, absV, absG, absC) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case (allHypV, allHypG, cEmb, cErase, cForget) of
                    (AllHypBelowCons _ _ AllHypBelowNil, AllHypBelowCons _ _ AllHypBelowNil, MkCompat _, MkCompat _, MkCompat _) -> True

-- | Compile-time and runtime checks for classical choice combinators, MLogical canonicity, and soundness models.
testNonComputableChoiceAndCanonicity :: Bool
testNonComputableChoiceAndCanonicity =
    let exT = extractTrueEq :: extractLogical NCTrue :~: PLTrue
        exF = extractFalseEq :: extractLogical NCFalse :~: PLFalse
        _exNe = extractTrueNeFalse :: extractLogical NCTrue :~: extractLogical NCFalse -> Void
        _logCons = logicalConsistent
        _logNe = logicalTrueNeFalse :: NCTerm [] MLogical (TYBoolEq True False) -> Void
        eqReflLog = evalLogical (NCBoolEqSym NCBoolEqRefl) :: True :~: True
        bTrue = logicalBoolCanonicity NCTrue
        bFalse = logicalBoolCanonicity NCFalse
        bNotT = logicalBoolCanonicity (NCApp VERefl ncLogicalNot NCTrue)
        bNotF = logicalBoolCanonicity (NCApp VERefl ncLogicalNot NCFalse)
        bBoxed =
            logicalBoolCanonicity
                ( NCIf
                    (NCApp VERefl ncLogicalNot NCFalse)
                    (NCFst (NCPair NCTrue (NCBoxPropL (NCLemSquash @[] @TYUnit))))
                    NCFalse
                )
        _evalLog = evalLogical (NCPair NCZero (NCSucc NCZero))
        decUnitTerm = ncDecBool TYUnit :: NCTerm [] MNonComputable TYBool
        decVoidTerm = ncDecBool TYVoid :: NCTerm [] MNonComputable TYBool
        chooseOrTerm = ncChooseOr (NCSquash TVLogical (NCInL NCTrue)) :: NCTerm [] MNonComputable (TYSum TYBool TYNat)
        epsTerm = ncHilbertEpsilon TYBool NCTrue (NCLam (NCVar ElemHere)) :: NCTerm [] MNonComputable TYBool
        famTerm =
            ncChooseFamily (NCLam (NCPropToNC (NCSquash TVNonComputable (NCVar ElemHere)))) ::
                NCTerm [] MNonComputable (TYArr MNonComputable TYBool TYBool)
        notInNCTerm = ncCallLogicalNotInNC (NCEmbed VELToNC NCTrue) :: NCTerm [] MNonComputable TYBool
        clDec = evalNCClassical TMNonComputable CENil decUnitTerm
        clDecV = evalNCClassical TMNonComputable CENil decVoidTerm
        clOr = evalNCClassical TMNonComputable CENil chooseOrTerm
        clEps = evalNCClassical TMNonComputable CENil epsTerm
        clFam = evalNCClassical TMNonComputable CENil famTerm
        clNot = evalNCClassical TMNonComputable CENil notInNCTerm
        _ncConsDir = nonComputableConsistentDirect
        _propConsDir = propConsistentDirect
        _ncNeDir = nonComputableTrueNeFalseDirect :: NCTerm [] MNonComputable (TYBoolEq True False) -> Void
        _propNeDir = propTrueNeFalseDirect :: NCTerm [] MProp (TYSquash (TYBoolEq True False)) -> Void
        _ncConsSet = nonComputableSetConsistent :: ChoiceOracle -> NCTerm [] MNonComputable TYVoid -> Void
        _propConsSet = propSetConsistent :: ChoiceOracle -> NCTerm [] MProp (TYSquash TYVoid) -> Void
        _ncNeSet = nonComputableSetTrueNeFalse :: ChoiceOracle -> NCTerm [] MNonComputable (TYBoolEq True False) -> Void
        _setUnit = setModelDecUnitElim
        _setVoid = setModelDecVoidElim
        _propDec = ncPropDecidable TYUnit :: NCTerm [] MNonComputable (TYSum TYUnit (TYArr MLogical TYUnit TYVoid))
        lemF = ncSemLEM NCPropFalse :: ncSemOr NCPropFalse (ncSemNeg NCPropFalse) :~: NCPropTrue
        lemT = ncSemLEM NCPropTrue :: ncSemOr NCPropTrue (ncSemNeg NCPropTrue) :~: NCPropTrue
        chT = ncSemChoiceTrue :: ncSemChoiceBool NCPropTrue :~: True
        chF = ncSemChoiceFalse :: ncSemChoiceBool NCPropFalse :~: False
        epsHit = ncSemHilbertEpsHit False :: ncSemHilbertEps False ncSemPredIsTrue :~: True
        epsFall = ncSemHilbertEpsFallback False :: ncSemHilbertEps False ncSemPredFalse :~: False
     in case (exT, exF, eqReflLog, lemF, lemT, chT, chF, epsHit, epsFall) of
            (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl) ->
                case (clDec, clDecV, clOr, clEps, clFam, clNot) of
                    (MkClassicalProp _, MkClassicalProp _, MkClassicalProp _, MkClassicalProp _, MkClassicalProp _, MkClassicalProp _) ->
                        bTrue && not bFalse && not bNotT && bNotF && bBoxed

-- | Verification tests for predicative universe levels and the 4-mode non-computable adjoint lattice.
adjointLevelNCTests :: List (Tuple2 String Bool)
adjointLevelNCTests =
    [ ("Adjoint.Level: universe-level join-semilattice, ACUI normal forms, decidable order, and strict irreflexivity", testLevelSemilatticeAndACUI)
    , ("Adjoint.Level: stratified Tarski universe, ULift, Hook-Howe Sigma bound, and ModeP boundary guard", testStratifiedUniverseAndBoundary)
    , ("Adjoint.NonComputable: 4-mode lattice, permitted transitions, and exact partiality/execution walls", testFourModeLatticeAndWalls)
    , ("Adjoint.NonComputable: 5-mode dual ghost-doubling theory, Lemma 9.2 value modes, and HOL homomorphisms", testFiveModeDualHOLBridge)
    , ("Adjoint.NonComputable: derived classical choice combinators, MLogical canonicity, and DN/set-model soundness", testNonComputableChoiceAndCanonicity)
    ]

-- | Standalone runner for the predicative universe-level and non-computable adjoint verification suite.
main :: IO Unit
main = do
    results <-
        mapM
            ( \(label, ok) -> do
                putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
                pure ok
            )
            adjointLevelNCTests
    let passed = length (filter id results)
        total = length results
    putStrLn ("Adjoint level/non-computable suite: " ++ show passed ++ "/" ++ show total ++ " passed.")
    unless (and results) exitFailure

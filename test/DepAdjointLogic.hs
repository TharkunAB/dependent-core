{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime verification tests for intuitionistic adjoint mode theories
("Data.Logic.Adjoint.Mode.Dependent"), the intuitionistic adjoint logic sequent
calculus and derived modalities ("Data.Logic.Adjoint.Sequent.Dependent"), and
the mechanization of Herbelin (TLCA 2005)
("Data.Logic.Adjoint.Herbelin.Dependent").
-}
module DepAdjointLogic (
    adjointLogicTests,
    main,
) where

import Control.Monad (unless)
import Data.Kind (Type)
import Data.Logic.Adjoint.Herbelin.Dependent
import Data.Logic.Adjoint.Mode.Dependent
import Data.Logic.Adjoint.Sequent.Dependent
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)
import System.Exit (exitFailure)

-- ---------------------------------------------------------------------------
-- 1. Strict forcing helpers for derivations, contexts, and proofs
-- ---------------------------------------------------------------------------

-- | Count entries in a 'CtxGe' witness to force its spine.
ctxGeSize :: forall {mode :: Type} {ge :: mode -> mode -> Type} {a :: Type} {m :: mode} {g :: [ModeAnn mode a]}. CtxGe ge m g -> Int
ctxGeSize CtxGeNil = 0
ctxGeSize (CtxGeCons g rest) = g `seq` (1 + ctxGeSize rest)

-- | Count entries in a 'CtxHasRule' witness to force its spine.
ctxHRSize :: forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {r :: StructRule} {g :: [ModeAnn mode a]}. CtxHasRule hasRule r g -> Int
ctxHRSize CtxHasRuleNil = 0
ctxHRSize (CtxHasRuleCons h rest) = h `seq` (1 + ctxHRSize rest)

-- | Count rule nodes in a 'Deriv' tree (strictly forcing cut-free outputs).
derivSize ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    Deriv cf mode ge hasRule atom g c ->
    Int
derivSize DId = 1
derivSize (DExch p d) = permSize p + derivSize d
derivSize (DWeak hw gac d) = hw `seq` gac `seq` (1 + derivSize d)
derivSize (DContr hc d) = hc `seq` (1 + derivSize d)
derivSize (DCut _ d1 d2) = 1 + derivSize d1 + derivSize d2
derivSize DOneR = 1
derivSize (DOneL gmc d) = gmc `seq` (1 + derivSize d)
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
derivSize (DTopR gge) = 1 + ctxGeSize gge
derivSize (DZeroL gmc gge) = gmc `seq` (1 + ctxGeSize gge)
derivSize (DUpR gmk gge d) = gmk `seq` (1 + ctxGeSize gge + derivSize d)
derivSize (DUpL gmk d) = gmk `seq` (1 + derivSize d)
derivSize (DDownR gmk d) = gmk `seq` (1 + derivSize d)
derivSize (DDownL gmk gkc d) = gmk `seq` gkc `seq` (1 + derivSize d)

-- | Count nodes in a 'Perm' witness.
permSize :: forall {a :: Type} {xs :: [a]} {ys :: [a]}. Perm xs ys -> Int
permSize PermRefl = 1
permSize PermSwap = 1
permSize (PermSkip p) = 1 + permSize p
permSize (PermTrans p q) = 1 + permSize p + permSize q

-- | Count nodes in an untyped @TT_Sigma^cc@ typing derivation.
hasTypeCCSize :: forall {g :: [FormCC]} {p :: PrfCC} {a :: FormCC}. HasTypeCC g p a -> Int
hasTypeCCSize (HCPair d) = 1 + hasTypeCCSize d
hasTypeCCSize (HCPrf d) = 1 + hasTypeCCSize d
hasTypeCCSize (HCRefl ss) = 1 + stepsCCSize ss
hasTypeCCSize (HCSubst d1 d2) = 1 + hasTypeCCSize d1 + hasTypeCCSize d2
hasTypeCCSize (HCCc d) = 1 + hasTypeCCSize d
hasTypeCCSize (HCTh _ d) = 1 + hasTypeCCSize d

-- | Count steps in 'StepsCC'.
stepsCCSize :: forall {t :: TermCC} {u :: TermCC}. StepsCC t u -> Int
stepsCCSize StepsCCRefl = 0
stepsCCSize (StepsCCStep _ ss) = 1 + stepsCCSize ss

-- | Count nodes in a typed @TT_Sigma^{cc_T}@ typing derivation.
hasTypeTSize :: forall {ef :: EtaFlag} {g :: [FormT]} {p :: PrfT} {a :: FormT}. HasTypeT ef g p a -> Int
hasTypeTSize (HTPair _ d) = 1 + hasTypeTSize d
hasTypeTSize (HTPrf _ d) = 1 + hasTypeTSize d
hasTypeTSize (HTRefl _ ss) = 1 + stepsTSize ss
hasTypeTSize (HTSubst _ _ _ d1 d2) = 1 + hasTypeTSize d1 + hasTypeTSize d2
hasTypeTSize (HTCc d) = 1 + hasTypeTSize d
hasTypeTSize (HTTh _ d) = 1 + hasTypeTSize d

-- | Count steps in 'StepsT'.
stepsTSize :: forall {ef :: EtaFlag} {t :: TermT} {u :: TermT}. StepsT ef t u -> Int
stepsTSize StepsTRefl = 0
stepsTSize (StepsTStep _ ss) = 1 + stepsTSize ss

-- | Count nodes in an 'InSem' witness.
inSemSize :: forall {v :: SemVal} {t :: SemType}. InSem v t -> Int
inSemSize InBullet = 1
inSemSize (InPair _ p) = 1 + inSemSize p

-- ---------------------------------------------------------------------------
-- 2. Concrete mode theory checks
-- ---------------------------------------------------------------------------

-- | Verify all four concrete mode theories, context independence, permissions, and refutations.
modeTheoryTests :: [(String, Bool)]
modeTheoryTests =
    [
        ( "LNL mode theory: U >= L, sigma(U) = {W, C}, sigma(L) = {}"
        , let gUL = mtTrans lnlModeTheory LNLGeRefl LNLGeUL
              hwU = mtMono lnlModeTheory LNLGeRefl LNLWeakU
              hcU = mtMono lnlModeTheory LNLGeRefl LNLContrU
              ctx = CtxGeCons gUL (CtxGeCons LNLGeRefl CtxGeNil) :: CtxGe LNLGe ModeL '[MkModeAnn ModeU '(), MkModeAnn ModeL '()]
              ctxU = CtxGeCons LNLGeRefl (CtxGeCons LNLGeRefl CtxGeNil) :: CtxGe LNLGe ModeU '[MkModeAnn ModeU '(), MkModeAnn ModeU '()]
              hrW = ctxHasRuleFromGe lnlModeTheory ctxU hwU
              hrC = ctxHasRuleFromGe lnlModeTheory ctxU hcU
              _noLGeU = lnlNotLGeU :: LNLGe ModeL ModeU -> Void
              _noWeakL = lnlLinearNoWeak :: LNLHasRule SRWeak ModeL -> Void
              _noContrL = lnlLinearNoContr :: LNLHasRule SRContr ModeL -> Void
           in lnlPerm ModeU == permBoth
                && lnlPerm ModeL == permNone
                && ctxGeSize ctx == 2
                && ctxHRSize hrW == 2
                && ctxHRSize hrC == 2
        )
    ,
        ( "Affine mode theory: U >= A >= L, sigma(U) = {W, C}, sigma(A) = {W}, sigma(L) = {}"
        , let gUL = mtTrans affineModeTheory AffGeUA AffGeAL
              hwU = mtMono affineModeTheory AffGeUA AffWeakA
              ctxA = CtxGeCons AffGeUA (CtxGeCons AffGeRefl CtxGeNil) :: CtxGe AffGe AffA '[MkModeAnn AffU '(), MkModeAnn AffA '()]
              ctxL = ctxGeTrans affineModeTheory ctxA AffGeAL
              hrW = ctxHasRuleFromGe affineModeTheory ctxA AffWeakA
              _noAGeU = affNotAGeU :: AffGe AffA AffU -> Void
              _noLGeA = affNotLGeA :: AffGe AffL AffA -> Void
              _noLGeU = affNotLGeU :: AffGe AffL AffU -> Void
              _noContrA = affNoContr :: AffHasRule SRContr AffA -> Void
              _noWeakL = affLinearNoWeak :: AffHasRule SRWeak AffL -> Void
              _noContrL = affLinearNoContr :: AffHasRule SRContr AffL -> Void
           in gUL
                `seq` hwU
                `seq` ( affinePerm AffU == permBoth
                            && affinePerm AffA == permWeak
                            && affinePerm AffL == permNone
                            && ctxGeSize ctxL == 2
                            && ctxHRSize hrW == 2
                      )
        )
    ,
        ( "Lax mode theory: T >= X, sigma(T) = sigma(X) = {W, C}"
        , let subTX = mtPermSub laxModeTheory LaxGeTX
              hwT = runPermSub subTX (LaxHasRuleAll :: LaxHasRule SRWeak LaxX)
              hcT = runPermSub subTX (LaxHasRuleAll :: LaxHasRule SRContr LaxX)
              ctxX = CtxGeCons LaxGeTX (CtxGeCons LaxGeRefl CtxGeNil) :: CtxGe LaxGe LaxX '[MkModeAnn LaxT '(), MkModeAnn LaxX '()]
              hrW = ctxHasRuleFromGe laxModeTheory ctxX (LaxHasRuleAll :: LaxHasRule SRWeak LaxX)
              hrC = ctxHasRuleFromGe laxModeTheory ctxX (LaxHasRuleAll :: LaxHasRule SRContr LaxX)
              _noXGeT = laxNotXGeT :: LaxGe LaxX LaxT -> Void
           in hwT
                `seq` hcT
                `seq` ( laxPerm LaxT == permBoth
                            && laxPerm LaxX == permBoth
                            && ctxGeSize ctxX == 2
                            && ctxHRSize hrW == 2
                            && ctxHRSize hrC == 2
                      )
        )
    ,
        ( "CBPV mode theory: V >= C, sigma(V) = {W, C}, sigma(C) = {}"
        , let gVC = mtTrans cbpvModeTheory CBPVGeRefl CBPVGeVC
              ctxV = CtxGeCons CBPVGeRefl (CtxGeCons CBPVGeRefl CtxGeNil) :: CtxGe CBPVGe ModeV '[MkModeAnn ModeV '(), MkModeAnn ModeV '()]
              ctxC = ctxGeTrans cbpvModeTheory ctxV gVC
              hrW = ctxHasRuleFromGe cbpvModeTheory ctxV CBPVWeakV
              hrC = ctxHasRuleFromGe cbpvModeTheory ctxV CBPVContrV
              _noCGeV = cbpvNotCGeV :: CBPVGe ModeC ModeV -> Void
              _noWeakC = cbpvCompNoWeak :: CBPVHasRule SRWeak ModeC -> Void
              _noContrC = cbpvCompNoContr :: CBPVHasRule SRContr ModeC -> Void
           in cbpvPerm ModeV == permBoth
                && cbpvPerm ModeC == permNone
                && ctxGeSize ctxC == 2
                && ctxHRSize hrW == 2
                && ctxHRSize hrC == 2
        )
    ,
        ( "Context independence split and permutation transport"
        , let ctx = CtxGeCons AffGeUL (CtxGeCons AffGeAL (CtxGeCons AffGeRefl CtxGeNil)) :: CtxGe AffGe AffL '[MkModeAnn AffU '(), MkModeAnn AffA '(), MkModeAnn AffL '()]
           in case ctxGeSplit [MkModeAnn AffU (), MkModeAnn AffA ()] ctx of
                MkSplitCtxGe c1 c2 ->
                    let swapped = permCtxGe PermSwap c1
                        rejoined = ctxGeAppend swapped c2
                     in ctxGeSize c1 == 2 && ctxGeSize c2 == 1 && ctxGeSize rejoined == 3
        )
    ,
        ( "Product mode theory (Lax x LNL): componentwise preorder, intersected permissions, and CtxGe/CtxHasRule projections"
        , let pm = prodModeTheory laxModeTheory lnlModeTheory
              g1 = mtTrans pm (MkProdGe LaxGeTX LNLGeRefl) (MkProdGe LaxGeRefl LNLGeUL) :: ProdGe LaxGe LNLGe (MkProdMode LaxT ModeU) (MkProdMode LaxX ModeL)
              hrW = mtMono pm (MkProdGe LaxGeTX LNLGeRefl) (MkProdHasRule LaxHasRuleAll LNLWeakU) :: ProdHasRule LaxHasRule LNLHasRule SRWeak (MkProdMode LaxT ModeU)
              ctxP =
                CtxGeCons g1 (CtxGeCons (mtRefl pm) CtxGeNil) ::
                    CtxGe (ProdGe LaxGe LNLGe) (MkProdMode LaxX ModeL) '[MkModeAnn (MkProdMode LaxT ModeU) '(), MkModeAnn (MkProdMode LaxX ModeL) '()]
              ctxU =
                CtxGeCons (MkProdGe LaxGeTX LNLGeRefl) (CtxGeCons (mtRefl pm) CtxGeNil) ::
                    CtxGe (ProdGe LaxGe LNLGe) (MkProdMode LaxX ModeU) '[MkModeAnn (MkProdMode LaxT ModeU) '(), MkModeAnn (MkProdMode LaxX ModeU) '()]
              ctx1 = ctxGeProdFst ctxP
              ctx2 = ctxGeProdSnd ctxP
              ctxP' =
                ctxGeProd
                    [MkModeAnn (MkProdMode LaxT ModeU) (), MkModeAnn (MkProdMode LaxX ModeL) ()]
                    ctx1
                    ctx2
              hrCtx = ctxHasRuleFromGe pm ctxU (MkProdHasRule LaxHasRuleAll LNLWeakU)
              hr1 = ctxHasRuleProdFst hrCtx
              hr2 = ctxHasRuleProdSnd hrCtx
              hrCtx' =
                ctxHasRuleProd
                    [MkModeAnn (MkProdMode LaxT ModeU) (), MkModeAnn (MkProdMode LaxX ModeU) ()]
                    hr1
                    hr2
              ipW = inPermAndIntro (InPermWeak :: InPerm SRWeak (MkStructPerm True True)) (InPermWeak :: InPerm SRWeak (MkStructPerm True False))
              ip1 = inPermAndFst (MkStructPerm True True) (MkStructPerm True False) ipW
              ip2 = inPermAndSnd (MkStructPerm True True) (MkStructPerm True False) ipW
           in hrW
                `seq` ip1
                `seq` ip2
                `seq` ( permAnd permBoth permWeak == permWeak
                            && permAnd permWeak permContr == permNone
                            && ctxGeSize ctxP' == 2
                            && ctxHRSize hrCtx' == 2
                      )
        )
    ]

-- ---------------------------------------------------------------------------
-- 3. Adjoint sequent calculus, derived Bang/Lax, and cut elimination checks
-- ---------------------------------------------------------------------------

-- | Concrete propositional atoms for sequent calculus tests.
data Atom = P | Q
    deriving (Eq, Show)

-- | Pin a polymorphic derivation to 'CutFree' without partial type signatures.
asCutFree ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    Deriv CutFree mode ge hasRule atom g c ->
    Deriv CutFree mode ge hasRule atom g c
asCutFree d = d

-- | Verify sequent calculus theorems, shifts, derived Bang, derived Lax, and cut elimination.
sequentTests :: [(String, Bool)]
sequentTests =
    [
        ( "Identity expansion (Theorem 5) across all connectives and shifts"
        , let wfP = WfAtom :: WfForm LNLGe (FAtom ModeL P) ModeL
              wfQ = WfAtom :: WfForm LNLGe (FAtom ModeL Q) ModeL
              wfComp =
                WfLolli
                    (WfTensor wfP (WfWith wfQ WfOne))
                    (WfPlus (WfDown LNLGeUL (WfUp LNLGeUL wfP)) (WfPlus WfTop WfZero))
              dId = asCutFree (idExpand lnlModeTheory wfComp)
              ind = derivIndependence lnlModeTheory dId
              _obstruction ::
                Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FAtom ModeL P)] (MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL P))) ->
                Void
              _obstruction = lnlIndependenceBlocksLinearUp
           in derivSize dId > 10 && ctxGeSize ind == 1
        )
    ,
        ( "Shift adjunction unit, counit, and cut-free transposes (FDown -| FUp)"
        , let wfPU = WfAtom :: WfForm LNLGe (FAtom ModeU P) ModeU
              wfQL = WfAtom :: WfForm LNLGe (FAtom ModeL Q) ModeL
              dUnit = asCutFree (shiftUnit lnlModeTheory LNLGeUL wfPU)
              dCounit = asCutFree (shiftCounit lnlModeTheory LNLGeUL wfQL)
              -- Transpose counit right: up^U_L Q_L |- up^U_L Q_L
              dRight = shiftAdjRight lnlModeTheory LNLGeUL CtxGeNil dCounit
              -- Transpose unit left: down^U_L P_U |- down^U_L P_U
              dLeft = shiftAdjLeft lnlModeTheory LNLGeUL dUnit
           in derivSize dUnit > 0
                && derivSize dCounit > 0
                && derivSize dRight > 0
                && derivSize dLeft > 0
        )
    ,
        ( "Derived LNL linear exponential (!A): dereliction, counit, weakening, contraction, digging, deletion, duplication"
        , let wfP = WfAtom :: WfForm LNLGe (FAtom ModeL P) ModeL
              dDerel = bangDereliction (DId :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FAtom ModeL P)] (MkModeAnn ModeL (FAtom ModeL P)))
              dCounit = asCutFree (bangCounit wfP)
              dWeak = bangWeak (DId :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FAtom ModeL Q)] (MkModeAnn ModeL (FAtom ModeL Q)))
              dDupBody = DTensorR dDerel dDerel
              dContr = bangContr dDupBody
              dDig = asCutFree (bangDigging wfP)
              dDel = asCutFree (bangDeletion :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (bangF (FAtom ModeL P))] (MkModeAnn ModeL (FOne ModeL)))
              dDup = asCutFree (bangDuplication wfP)
           in derivSize dDerel > 0
                && derivSize dCounit > 0
                && derivSize dWeak > 0
                && derivSize dContr > 0
                && derivSize dDig > 0
                && derivSize dDel > 0
                && derivSize dDup > 0
        )
    ,
        ( "Derived LNL promotion on multi-entry context [!P, !Q] |- !(P * Q)"
        , let dP = bangDereliction (DId :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FAtom ModeL P)] (MkModeAnn ModeL (FAtom ModeL P)))
              dQ = bangDereliction (DId :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FAtom ModeL Q)] (MkModeAnn ModeL (FAtom ModeL Q)))
              dPair = DTensorR dP dQ
              dProm = bangPromotion [FAtom ModeL P, FAtom ModeL Q] dPair
           in derivSize dProm > 5 && ctxGeSize (derivIndependence lnlModeTheory dProm) == 2
        )
    ,
        ( "Derived Lax monad: return, fmap, join, strength, and contextual bind"
        , let wfP = WfAtom :: WfForm LaxGe (FAtom LaxT P) LaxT
              wfQ = WfAtom :: WfForm LaxGe (FAtom LaxT Q) LaxT
              dRet = asCutFree (laxReturn wfP)
              dFmap = laxFmap (DId :: Deriv CutFree LaxMode LaxGe LaxHasRule Atom '[MkModeAnn LaxT (FAtom LaxT P)] (MkModeAnn LaxT (FAtom LaxT P)))
              dJoin = asCutFree (laxJoin wfP)
              dStr = asCutFree (laxStrength wfP wfQ)
              -- Contextual bind: from [P_T, Q_T] |- Lax (P_T * Q_T) derive [Lax P_T, Q_T] |- Lax (P_T * Q_T)
              dBody = DUpR LaxGeTX (CtxGeCons LaxGeRefl (CtxGeCons LaxGeRefl CtxGeNil)) (DDownR LaxGeTX (DTensorR DId DId))
              dBind = laxBind dBody
           in derivSize dRet > 0
                && derivSize dFmap > 0
                && derivSize dJoin > 0
                && derivSize dStr > 0
                && derivSize dBind > 0
        )
    ,
        ( "Cut elimination (Theorems 3 & 4): triangle identity on LNL shifts and contraction cut on !P"
        , let wfP = WfAtom :: WfForm LNLGe (FAtom ModeL P) ModeL
              wfBangP = wfBang wfP
              -- WithCut derivation: [!P] |- !P * !P cut with [!P * !P] |- P * P
              dDup :: Deriv WithCut LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (bangF (FAtom ModeL P))] (MkModeAnn ModeL (FTensor ModeL (bangF (FAtom ModeL P)) (bangF (FAtom ModeL P))))
              dDup = bangDuplication wfP
              dUsePair :: Deriv WithCut LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FTensor ModeL (bangF (FAtom ModeL P)) (bangF (FAtom ModeL P)))] (MkModeAnn ModeL (FTensor ModeL (FAtom ModeL P) (FAtom ModeL P)))
              dUsePair = DTensorL (DTensorR (bangCounit wfP) (bangCounit wfP))
              dWithCut = DCut (WfTensor wfBangP wfBangP) dDup dUsePair
              dCutFree = cutElim lnlModeTheory dWithCut
              -- Also cut Lax return into Lax join: [P_T] |- Lax P_T -> [P_T] |- Lax (Lax P_T) -> [P_T] |- Lax P_T
              wfPT = WfAtom :: WfForm LaxGe (FAtom LaxT P) LaxT
              dLaxWithCut =
                DCut
                    (wfLax (wfLax wfPT))
                    (DCut (wfLax wfPT) (laxReturn wfPT) (laxReturn (wfLax wfPT)))
                    (laxJoin wfPT)
              dLaxCutFree = cutElim laxModeTheory dLaxWithCut
           in derivSize dCutFree > 0
                && ctxGeSize (derivIndependence lnlModeTheory dCutFree) == 1
                && derivSize dLaxCutFree > 0
                && ctxGeSize (derivIndependence laxModeTheory dLaxCutFree) == 1
        )
    ,
        ( "Cut admissibility on lollipop beta-reduction and weakening cut"
        , let wfP = WfAtom :: WfForm LNLGe (FAtom ModeL P) ModeL
              wfQ = WfAtom :: WfForm LNLGe (FAtom ModeL Q) ModeL
              -- [P_L] |- Q_L -o (P_L * Q_L)
              dLam :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FAtom ModeL P)] (MkModeAnn ModeL (FLolli ModeL (FAtom ModeL Q) (FTensor ModeL (FAtom ModeL P) (FAtom ModeL Q))))
              dLam = DLolliR (DExch PermSwap (DTensorR DId DId))
              -- [Q_L -o (P_L * Q_L), Q_L] |- P_L * Q_L
              dApp :: Deriv CutFree LNLMode LNLGe LNLHasRule Atom '[MkModeAnn ModeL (FLolli ModeL (FAtom ModeL Q) (FTensor ModeL (FAtom ModeL P) (FAtom ModeL Q))), MkModeAnn ModeL (FAtom ModeL Q)] (MkModeAnn ModeL (FTensor ModeL (FAtom ModeL P) (FAtom ModeL Q)))
              dApp = DLolliL DId (idExpand lnlModeTheory (WfTensor wfP wfQ))
              dBeta = cutAdmissible lnlModeTheory (WfLolli wfQ (WfTensor wfP wfQ)) dLam dApp
              -- Weakening cut in Lax mode: cut [P_T] |- P_T into weakened [P_T, Q_T] |- Q_T
              wfPT = WfAtom :: WfForm LaxGe (FAtom LaxT P) LaxT
              dWeakCut =
                cutAdmissible
                    laxModeTheory
                    wfPT
                    (DId :: Deriv CutFree LaxMode LaxGe LaxHasRule Atom '[MkModeAnn LaxT (FAtom LaxT P)] (MkModeAnn LaxT (FAtom LaxT P)))
                    (DWeak LaxHasRuleAll LaxGeRefl (DId :: Deriv CutFree LaxMode LaxGe LaxHasRule Atom '[MkModeAnn LaxT (FAtom LaxT Q)] (MkModeAnn LaxT (FAtom LaxT Q))))
           in derivSize dBeta > 0 && derivSize dWeakCut > 0
        )
    ]

-- ---------------------------------------------------------------------------
-- 4. Herbelin (TLCA 2005) mechanization checks
-- ---------------------------------------------------------------------------

-- | Concrete test formula @1 = 0@ (representing @x = z@ for @x = 0@ under Sigma) in @TT_Sigma^{cc_T}@.
testEqZ0 :: FormT
testEqZ0 = TFEq (TTVar (Succ Zero)) (TTVar Zero)

-- | Concrete classical witness in @TT_Sigma^{cc_T}@ without @eta_cc@.
testClassicPrf :: PrfT
testClassicPrf = TPCc (TFSigma testEqZ0) (TPPair (TTVar Zero) TPRefl)

-- | Proof that @Zero /= Succ Zero@.
zeroNeqOne :: (Zero :~: Succ Zero) -> Void
zeroNeqOne eq = case eq of {}

-- | Verify all propositions, lemmas, corollaries, and models of Herbelin (TLCA 2005).
herbelinTests :: [(String, Bool)]
herbelinTests =
    [
        ( "Herbelin Prop 1 (Section 2.1): TT_Sigma non-degeneracy via D = Bool model"
        , let _nonDeg01 :: foreach (p :: Prf0) -> HasType0 p (F0Eq (T0Var Zero) (T0Var (Succ Zero))) -> Void
              _nonDeg01 = ttSigmaNonDegenerate Zero (Succ Zero) zeroNeqOne
              -- Positive soundness check on a concrete TT_Sigma Sigma-pair derivation
              dPair :: HasType0 (P0Pair (T0Var Zero) P0Refl) (F0Sigma (F0Eq (T0Var Zero) (T0Var (Succ Zero))))
              dPair = H0Pair (F0Eq (T0Var Zero) (T0Var (Succ Zero))) (H0Refl (T0Var Zero) Steps0Refl)
              semWitness = soundness0 (EnvInit Zero) (P0Pair (T0Var Zero) P0Refl) dPair
           in inSemSize semWitness == 2
        )
    ,
        ( "Herbelin Prop 2 (Section 2.3): untyped TT_Sigma^cc derives x = y for (0, 1) and (2, 5)"
        , let n2 = Succ (Succ Zero)
              n5 = Succ (Succ (Succ n2))
           in case (herbelinCollapse Zero (Succ Zero), herbelinCollapse n2 n5) of
                (MkDerivableCC d01, MkDerivableCC d25) ->
                    hasTypeCCSize d01 > 5 && hasTypeCCSize d25 > 5
        )
    ,
        ( "Herbelin Lemma 3, Prop 4, Cor 5 (Sections 2.4-2.5): typed TT_Sigma^{cc_T} without eta_cc is sound and non-degenerate"
        , let _nonDegT01 :: foreach (p :: PrfT) -> HasTypeT NoEta '[] p (TFEq (TTVar Zero) (TTVar (Succ Zero))) -> Void
              _nonDegT01 = ttSigmaTypedNoEtaNonDegenerate Zero (Succ Zero) zeroNeqOne
              dClassic :: HasTypeT NoEta '[] testClassicPrf (TFSigma testEqZ0)
              dClassic = HTCc (HTPair testEqZ0 (HTRefl (TTVar Zero) StepsTRefl))
              semT = soundnessTNoEta (EnvInit Zero) testClassicPrf AllEmptyTNil dClassic
              zetaStep :: StepT NoEta (TTWit testClassicPrf) (TTCc testEqZ0 (TTWit (wrapWitPrfT Zero (TPPair (TTVar Zero) TPRefl))))
              zetaStep = STZetaWit
              eqZeta = evalStepTNoEta @(EnvInit Zero) zetaStep
              eqSubst = evalSubstFormTTop (EnvInit Zero) (TTVar Zero) testEqZ0
           in case (eqZeta, eqSubst) of
                (Refl, Refl) -> inSemSize semT == 2
        )
    ,
        ( "Herbelin Section 2.5 model refutes eta_cc directly"
        , let _refuteEta = etaRefutedByModel
              vLhs = evalTermT (EnvInit (Succ Zero)) (TTCc (TFEq (TTVar (Succ Zero)) (TTVar Zero)) (TTVar (Succ Zero)))
              vRhs = evalTermT (EnvInit (Succ Zero)) (TTVar (Succ Zero))
           in vLhs == False && vRhs == True
        )
    ,
        ( "Herbelin Prop 6 (Section 2.6): adding eta_cc to TT_Sigma^{cc_T} re-derives x = y for (0, 1) and (3, 7)"
        , let n3 = Succ (Succ (Succ Zero))
              n7 = Succ (Succ (Succ (Succ n3)))
           in case (herbelinTypedEtaCollapse Zero (Succ Zero), herbelinTypedEtaCollapse n3 n7) of
                (MkDerivableT d01, MkDerivableT d37) ->
                    hasTypeTSize d01 > 3 && hasTypeTSize d37 > 3
        )
    ]

-- | All runtime checks for the public adjoint logic and Herbelin (2005) stack.
adjointLogicTests :: [(String, Bool)]
adjointLogicTests = modeTheoryTests ++ sequentTests ++ herbelinTests

-- | Standalone runner printing one PASS/FAIL line per check.
main :: IO ()
main = do
    results <-
        mapM
            ( \(label, ok) -> do
                putStrLn ((if ok then "PASS " else "FAIL ") ++ label)
                pure ok
            )
            adjointLogicTests
    putStrLn ("Adjoint logic suite: " ++ show (length (filter id results)) ++ "/" ++ show (length results) ++ " passed.")
    unless (and results) exitFailure

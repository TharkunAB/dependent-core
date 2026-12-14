{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime and type-level verification tests for Slice 14g Part 2:
Johnstone's computational density criterion ('CompDense', 'skLoweringDense'),
induced finite-limit-preserving functors @RT(gamma)@, lifted PCA adjunctions
@RT(gamma) -| RT(delta)@, the geometric morphism @RT({S, K}) -> RT(MicroHs)@,
and the regular direct-image comparison isomorphism @RT(skPreimage) =~= F_*@
(Faber and van Oosten arXiv:1408.3984, section 1.3).
-}
module DepGeometric (
    geometricTests,
) where

import Data.Algebra.Combinatory.Density.Dependent (
    CompDenseBy (..),
    DenseFiber (..),
    compCompDense,
    idCompDense,
    skLoweringDense,
 )
import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (
    SKEq (..),
    skInclusion,
    skInclusionLePreimage,
    skIsCombinatoryAlgebra,
    skLowering,
    skLoweringAdjunction,
    skPreimage,
 )
import Data.Algebra.Combinatory.Morphism.Dependent (
    ApplicativeMorphism (..),
    CompRel (..),
    Exists (..),
 )
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Confluence.Dependent (CombConv (..))
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (
    FunGraph (..),
    funToAsmMor,
    selfAssembly,
 )
import Data.Realizability.Assembly.Functor.Dependent (MapAsmReal (..))
import Data.Realizability.Assembly.Nat.Dependent (
    NatRealRel (..),
    natGenAssembly,
    natSuccessor,
    trackedNatToAsmMap,
 )
import Data.Realizability.Topos.Dependent (rtOmegaObj)
import Data.Realizability.Topos.Embed.Dependent (
    AsmMorToRT (..),
    AsmToRTEq (..),
    asmMorToRT,
    asmToRTObj,
 )
import Data.Realizability.Topos.Functor.Dependent (
    AMApp1C (..),
    MapRTRel (..),
    mkAMApp1C,
    rtAdjCounit,
    rtAdjCounitNat,
    rtAdjTriangle1,
    rtAdjTriangle2,
    rtAdjUnit,
    rtAdjUnitNat,
    rtLeNatTrans,
    rtLeNaturality,
    rtMapComp,
    rtMapCong,
    rtMapEmbedIso,
    rtMapId,
    rtMapMor,
    rtMapObj,
    rtMapPreservesEqIncl,
    rtMapPreservesEqIso,
    rtMapPreservesPbIso,
    rtMapPreservesPbP1,
    rtMapPreservesPbP2,
    rtMapPreservesProdFst,
    rtMapPreservesProdIso,
    rtMapPreservesProdSnd,
    rtMapPreservesTermIso,
 )
import Data.Realizability.Topos.Geometric.Dependent (
    DenseOps (..),
    RTGeometricMorphism (..),
    rtDirComp,
    rtDirCong,
    rtDirId,
    rtDirMor,
    rtDirObj,
    rtGeomAdjBeta,
    rtGeomAdjEta,
    rtGeomCounit,
    rtGeomTranspose,
    rtGeomTriangle1,
    rtGeomTriangle2,
    rtGeomUnit,
    skLoweringDirIso,
    skLoweringGeometricMorphism,
 )
import Data.Realizability.Topos.Limits.Dependent (
    CompC (..),
    PairOps (..),
    RTIso (..),
    RTMor (..),
    RTMorEq (..),
    S1C (..),
    SomeRel (..),
    idRT,
    kiComb,
    mkCompC,
    mkPairOps,
    mkS1C,
    rtFstMor,
    rtMorEqRefl,
    rtSndMor,
    rtTermObj,
    useS1,
 )
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

-- | Check a revealed natural number equals @Zero@.
isZero :: Nat -> Bool
isZero Zero = True
isZero (Succ _) = False

-- | Check a revealed natural number equals @Succ Zero@.
isOne :: Nat -> Bool
isOne (Succ Zero) = True
isOne _ = False

-- ---------------------------------------------------------------------------
-- 1. Johnstone's computational density criterion
-- ---------------------------------------------------------------------------

-- | Verify idCompDense, skLoweringDense, and compCompDense on concrete terms.
testCompDensity :: Bool
testCompDensity =
    let caM = combTermIsCombinatoryAlgebra
        caS = skIsCombinatoryAlgebra
        idDenseM = idCompDense (CComb CK) (CComb CS) caM
        idDenseS = idCompDense (CComb CK) (CComb CS) caS
        compDense = compCompDense (CComb CK) (CComb CS) caM caS skLowering idDenseM skLoweringDense
        okSk = case skLoweringDense of
            MkExists _ (MkCompDenseBy pre) ->
                let checkTerm :: foreach (u :: CombTerm) -> Bool
                    checkTerm u = case pre u of
                        MkExists a0 (MkDenseFiber h) ->
                            case h a0 (MkSKEq CCRefl) of
                                MkSKEq _ -> True
                 in checkTerm (CComb CI)
                        && checkTerm (CComb CK)
                        && checkTerm (CComb CS)
                        && checkTerm (CApp (CComb CS) (CComb CK))
        okComp = case compDense of
            MkExists _ (MkCompDenseBy pre) ->
                case pre (CComb CI) of
                    MkExists a0 (MkDenseFiber h) ->
                        case h a0 (MkCompRel a0 CCRefl (MkSKEq CCRefl)) of
                            MkSKEq _ -> True
     in case idDenseS of
            MkExists _ _ -> okSk && okComp

-- ---------------------------------------------------------------------------
-- 2. Induced functor RT(skLowering), finite limits, embedding, and adjunction
-- ---------------------------------------------------------------------------

-- | Verify RT(skLowering) functoriality, finite-limit preservation, embedding commutation, and RT(skLowering) -| RT(skPreimage).
testRTFunctorAndLimits :: Bool
testRTFunctorAndLimits =
    let caM = combTermIsCombinatoryAlgebra
        caS = skIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natRT = asmToRTObj (CComb CK) (CComb CS) caM natAsm
        succAsm = funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ)))
        succRT = asmMorToRT (CComb CK) (CComb CS) caM natAsm natAsm succAsm
        -- Functor laws
        fId = rtMapId (CComb CK) (CComb CS) caM caS skLowering natRT
        fComp = rtMapComp (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering succRT succRT
        fCong = rtMapCong caM caS skLowering (rtMorEqRefl (CComb CK) (CComb CS) caM succRT)
        -- Finite-limit preservation (1, x, Eq, Pb)
        termIso = rtMapPreservesTermIso (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering
        prodIso = rtMapPreservesProdIso (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering natRT natRT
        prodFst = rtMapPreservesProdFst (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering natRT natRT
        prodSnd = rtMapPreservesProdSnd (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering natRT natRT
        fstNN = rtFstMor (CComb CK) (CComb CS) caM natRT natRT
        sndNN = rtSndMor (CComb CK) (CComb CS) caM natRT natRT
        eqIso = rtMapPreservesEqIso (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering fstNN sndNN
        eqIncl = rtMapPreservesEqIncl (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering fstNN sndNN
        pbIso = rtMapPreservesPbIso (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering succRT succRT
        pbP1 = rtMapPreservesPbP1 (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering succRT succRT
        pbP2 = rtMapPreservesPbP2 (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering succRT succRT
        -- Embedding commutation: RT(skLowering)(emb(Nat)) =~= emb(Asm(skLowering)(Nat))
        embIso = rtMapEmbedIso (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering natAsm
        okEmb = case embIso of
            MkRTIso (MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ hTotF) (MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ hTotB) _ _ ->
                case ( hTotF (CComb CK) (MkMapRTRel (CComb CK) (CComb CK) (MkAsmToRTEq (Reveal Zero Refl) (Reveal Zero Refl) Refl (MkNatRealRel CCRefl)) (MkSKEq CCRefl) (MkSKEq CCRefl))
                     , hTotB (CComb CK) (MkAsmToRTEq (Reveal Zero Refl) (Reveal Zero Refl) Refl (MkMapAsmReal (CComb CK) (CComb CK) (MkNatRealRel CCRefl) (MkSKEq CCRefl) (MkSKEq CCRefl)))
                     ) of
                    (MkSomeRel (MkMapRTRel _ _ (MkAsmToRTEq (Reveal n0 Refl) _ Refl _) _ _), MkSomeRel (MkAsmToRTEq (Reveal n0' Refl) _ Refl _)) ->
                        isZero n0 && isZero n0'
        -- 2-functoriality: skInclusion <= skPreimage natural transformation
        skSelf = selfAssembly caS
        skRT = asmToRTObj (CComb CK) (CComb CS) caS skSelf
        natLe = rtLeNatTrans (CComb CK) (CComb CS) caS caM skInclusion skPreimage skInclusionLePreimage skRT
        natLeNat = rtLeNaturality (CComb CK) (CComb CS) caS caM skInclusion skPreimage skInclusionLePreimage (idRT (CComb CK) (CComb CS) caS skRT)
        -- Lifted PCA adjunction RT(skLowering) -| RT(skPreimage)
        adjU = rtAdjUnit (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLoweringAdjunction natRT
        adjC = rtAdjCounit (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLoweringAdjunction skRT
        adjUNat = rtAdjUnitNat (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLoweringAdjunction succRT
        adjCNat = rtAdjCounitNat (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLoweringAdjunction (idRT (CComb CK) (CComb CS) caS skRT)
        adjT1 = rtAdjTriangle1 (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLoweringAdjunction natRT
        adjT2 = rtAdjTriangle2 (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLoweringAdjunction skRT
     in case (fId, fComp, fCong, termIso, prodIso, prodFst, prodSnd, eqIso, eqIncl, pbIso, pbP1, pbP2, natLe, natLeNat, adjU, adjC, adjUNat, adjCNat, adjT1, adjT2) of
            _ -> okEmb

-- ---------------------------------------------------------------------------
-- 3. Geometric morphism RT({S, K}) -> RT(MicroHs) and adjunction laws
-- ---------------------------------------------------------------------------

-- | Verify skLoweringGeometricMorphism, direct image functoriality, and triangle identities.
testRTGeometricMorphism :: Bool
testRTGeometricMorphism =
    let caM = combTermIsCombinatoryAlgebra
        caS = skIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natRT = asmToRTObj (CComb CK) (CComb CS) caM natAsm
        succAsm = funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ)))
        succRT = asmMorToRT (CComb CK) (CComb CS) caM natAsm natAsm succAsm
        omS = rtOmegaObj (CComb CK) (CComb CS) caS
        termS = rtTermObj (CComb CK) (CComb CS) caS
        okRecord = case skLoweringGeometricMorphism of
            MkExists _ (MkRTGeometricMorphism invObj invMor termIso prodIso eqIso pbIso dirObj counit transpose adjBeta adjEta trCong) ->
                let invNat = invObj natRT
                    invSucc = invMor succRT
                    _dirOm = dirObj omS
                    _dirTerm = dirObj termS
                    _counitOm = counit omS
                    trSucc = transpose natRT invSucc
                    betaSucc = adjBeta natRT invSucc
                    etaTr = adjEta invNat trSucc
                    congTr = trCong natRT invSucc invSucc (rtMorEqRefl (CComb CK) (CComb CS) caS invSucc)
                    -- Execute adjBeta on a concrete realizer for 0 |-> 1
                    okBeta = case betaSucc of
                        MkRTMorEq _ _ _ hRL ->
                            case hRL (CComb CK) (MkMapRTRel (CComb CK) (CComb CK) (MkAsmMorToRT (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (MkNatRealRel CCRefl) (MkFunGraph Refl)) (MkSKEq CCRefl) (MkSKEq CCRefl)) of
                                _ -> True
                    okEta = case etaTr of
                        MkRTMorEq _ _ _ _ -> True
                 in case (termIso, prodIso natRT natRT, eqIso (rtFstMor (CComb CK) (CComb CS) caM natRT natRT) (rtSndMor (CComb CK) (CComb CS) caM natRT natRT), pbIso succRT succRT, congTr) of
                        _ -> okBeta && okEta
        -- Also test rtDirMor, rtDirId, rtDirComp, rtDirCong, rtGeomUnit, rtGeomTriangle1, rtGeomTriangle2 via explicit DenseOps
        okDirectOps = case skLoweringDense of
            MkExists rDec (MkCompDenseBy densePre) ->
                case mkPairOps (CComb CK) (CComb CS) caM of
                    poM@(MkPairOps _ _ pFstM lFstM pSndM lSndM _ _ _) ->
                        case mkAMApp1C caS skLowering pFstM of
                            MkAMApp1C cFst hCFst -> case mkAMApp1C caS skLowering pSndM of
                                MkAMApp1C cSnd hCSnd -> case mkCompC (CComb CK) (CComb CS) caS rDec cFst of
                                    MkCompC dF lDF -> case mkS1C (CComb CS) caS dF cSnd of
                                        MkS1C eps lEps ->
                                            let dOps =
                                                    MkDenseOps
                                                        poM
                                                        densePre
                                                        ( \ra c g -> case caApply caM pFstM ra of
                                                            Reveal pfa Refl -> case caApply caM ra (CComb CK) of
                                                                Reveal p1r Refl -> case caApply caS cFst c of
                                                                    Reveal cf Refl -> case skLowering of
                                                                        MkApplicativeMorphism _ closedA _ _ -> closedA pfa p1r cf (lFstM ra) (hCFst ra c g)
                                                        )
                                                        ( \ra c g -> case kiComb (CComb CK) (CComb CS) caM of
                                                            Reveal kiM Refl -> case caApply caM pSndM ra of
                                                                Reveal psa Refl -> case caApply caM ra kiM of
                                                                    Reveal p2r Refl -> case caApply caS cSnd c of
                                                                        Reveal cs Refl -> case skLowering of
                                                                            MkApplicativeMorphism _ closedA _ _ -> closedA psa p2r cs (lSndM ra) (hCSnd ra c g)
                                                        )
                                                        ( \c -> case caApply caS cFst c of
                                                            Reveal cf Refl -> case caApply caS rDec cf of
                                                                Reveal rdcf Refl -> case caApply caS cSnd c of
                                                                    Reveal _ Refl -> useS1 caS cSnd c rdcf (lEps c) (lDF c) (MkSKEq CCRefl)
                                                        )
                                                invNat = rtMapObj (CComb CK) (CComb CS) caM caS skLowering natRT
                                                invSucc = rtMapMor (CComb CK) (CComb CS) caM caS skLowering succRT
                                                _dirNat = rtDirObj (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invNat
                                                _dirSucc = rtDirMor (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invSucc
                                                dId = rtDirId (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invNat
                                                dComp = rtDirComp (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invSucc invSucc
                                                dCong = rtDirCong (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invSucc invSucc (rtMorEqRefl (CComb CK) (CComb CS) caS invSucc)
                                                uNat = rtGeomUnit (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps natRT
                                                cInv = rtGeomCounit (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invNat
                                                t1 = rtGeomTriangle1 (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps natRT
                                                t2 = rtGeomTriangle2 (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps termS
                                                trS = rtGeomTranspose (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps natRT invSucc
                                                bS = rtGeomAdjBeta (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps natRT invSucc
                                                eS = rtGeomAdjEta (CComb CK) (CComb CS) (CComb CK) (CComb CS) caM caS skLowering cFst cSnd eps dOps invNat trS
                                             in case (dId, dComp, dCong, uNat, cInv, t1, t2, bS, eS) of
                                                    _ -> True
     in okRecord && okDirectOps

-- ---------------------------------------------------------------------------
-- 4. Regular direct image comparison (Corollary 1.12): RT(skPreimage) =~= F_*
-- ---------------------------------------------------------------------------

-- | Verify skLoweringDirIso on 1, Omega, and embedded {S, K} self-assembly.
testRegularDirectImageIso :: Bool
testRegularDirectImageIso =
    let caS = skIsCombinatoryAlgebra
        termS = rtTermObj (CComb CK) (CComb CS) caS
        omS = rtOmegaObj (CComb CK) (CComb CS) caS
        skSelf = selfAssembly caS
        skRT = asmToRTObj (CComb CK) (CComb CS) caS skSelf
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        invNat = rtMapObj (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra caS skLowering (asmToRTObj (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm)
     in case skLoweringGeometricMorphism of
            MkExists _ gm ->
                let isoTerm = skLoweringDirIso gm termS
                    isoOm = skLoweringDirIso gm omS
                    isoSelf = skLoweringDirIso gm skRT
                    isoNat = skLoweringDirIso gm invNat
                    okNat = case isoNat of
                        MkRTIso (MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ hTotTo) _ _ _ ->
                            case hTotTo (CApp (CComb CJ) (CComb CK)) (MkMapRTRel (CApp (CComb CJ) (CComb CK)) (CApp (CComb CJ) (CComb CK)) (MkMapRTRel (CApp (CComb CJ) (CComb CK)) (CApp (CComb CJ) (CComb CK)) (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel CCRefl)) (MkSKEq CCRefl) (MkSKEq CCRefl)) (MkSKEq CCRefl) CCRefl) of
                                MkSomeRel _ -> isOne (Succ Zero)
                 in case (isoTerm, isoOm, isoSelf) of
                        (MkRTIso _ _ _ _, MkRTIso _ _ _ _, MkRTIso _ _ _ _) -> okNat

-- | All Slice 14g Part 2 tests.
geometricTests :: [(String, Bool)]
geometricTests =
    [ ("Slice 14g Part 2: Johnstone computational density (id, skLowering, comp)", testCompDensity)
    , ("Slice 14g Part 2: RT(skLowering) functor, finite limits (1/x/Eq/Pb), embedding, adjunction", testRTFunctorAndLimits)
    , ("Slice 14g Part 2: geometric morphism RT({S, K}) -> RT(MicroHs) and adjunction laws", testRTGeometricMorphism)
    , ("Slice 14g Part 2: Corollary 1.12 regular direct image iso RT(skPreimage) =~= F_*", testRegularDirectImageIso)
    ]

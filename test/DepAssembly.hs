{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Tests for Slices 14d and 14g: general assemblies, finite limits,
modest sets and PERs (including impredicative System F intersections),
modest-codomain exponentials (CCC structure), the natural-number assembly
bridge, and Longley's induced assembly functors for Slice 14b compilers.

No kernel module imports the library modules, so the gate compiles them
through this module.
-}
module DepAssembly (assemblyTests) where

import Data.Algebra.Combinatory.Lowering.Dependent (
    SKEq (..),
    skInclusion,
    skInclusionLePreimage,
    skIsCombinatoryAlgebra,
    skLowering,
 )
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Confluence.Dependent (CombConv (..), combConvAppR)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK)
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp, skToIota)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (
    AsmMap (..),
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    AsmUnit (..),
    Assembly (..),
    BangGr (..),
    FstGr (..),
    FunGraph (..),
    PairGr (..),
    SndGr (..),
    asmMorAssoc,
    asmMorIdLeft,
    asmMorIdRight,
    bangAsmMor,
    bangAsmUnique,
    compAsmMor,
    discreteSetoid,
    eqAssembly,
    eqBeta,
    eqFactorAsmMor,
    eqForks,
    eqInclAsmMor,
    eqUnique,
    fstAsmMor,
    funToAsmMor,
    idAsmMor,
    pairAsmMor,
    pbAssembly,
    pbBeta1,
    pbBeta2,
    pbFactorAsmMor,
    pbFstAsmMor,
    pbSndAsmMor,
    pbSquare,
    pbUnique,
    prodAssembly,
    prodBetaFst,
    prodBetaSnd,
    prodUnique,
    sndAsmMor,
    unitAssembly,
 )
import Data.Realizability.Assembly.Exponential.Dependent (
    ProdMapGr (..),
    curryModExpMor,
    evalModExpMor,
    expAsmIsModest,
    expAssembly,
    modExpAssembly,
    modExpBeta,
    modExpEta,
    modExpIsModest,
    prodMapAsmMor,
 )
import Data.Realizability.Assembly.Functor.Dependent (
    asmFunctorComp,
    asmFunctorId,
    asmIdFrom,
    asmIdTo,
    asmLeNatTrans,
    asmLeNaturality,
    asmPreservesEqFrom,
    asmPreservesEqTo,
    asmPreservesPbFrom,
    asmPreservesPbTo,
    asmPreservesProdFrom,
    asmPreservesProdTo,
    asmPreservesUnitFrom,
    asmPreservesUnitTo,
    skInclusionAsmObj,
    skLoweringAsmCounit,
    skLoweringAsmMor,
    skLoweringAsmObj,
    skLoweringAsmUnit,
    skPreimageAsmObj,
    skToIotaAsmMor,
    skToIotaAsmObj,
 )
import Data.Realizability.Assembly.Modest.Dependent (
    ArrowPER (..),
    IntersectPER (..),
    IsModest (..),
    ModestPER (..),
    PERMap (..),
    PolyIdBody,
    arrowIsPER,
    churchFalsePER,
    churchTruePER,
    eqIsModest,
    intersectIsPER,
    modPerRoundTrip1,
    modPerRoundTrip2,
    modToPerMor,
    modestToIsPER,
    pbIsModest,
    perDomAssembly,
    perDomIsModest,
    perMapToAsmMor,
    perRoundTripFrom,
    perRoundTripTo,
    perToModMor,
    polyIdPER,
    prodIsModest,
    unitIsModest,
 )
import Data.Realizability.Assembly.Nat.Dependent (
    NatAssembly (..),
    NatRealRel (..),
    TrackedNatMap (..),
    composeNatMaps,
    degenerateNatNotModest,
    natAssembly,
    natGenAssembly,
    natIdentity,
    natMapAssociative,
    natMapLeftUnit,
    natMapRightUnit,
    natSKGenAssembly,
    natSuccessor,
    scottNatIsModest,
    trackedNatToAsmMap,
 )
import Data.Realizability.SystemT.Dependent (numeralC)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

cK, cS, cI :: CombTerm
cK = CComb CK
cS = CComb CS
cI = CApp (CApp cS cK) cK

-- | Scott-numeral natural-number assembly over the combinator term model.
scottNatAsm :: Assembly CombTerm CombConv Nat (:~:) (NatRealRel (CComb CK) (CComb CJ))
scottNatAsm = natGenAssembly (CComb CK) (CComb CJ)

-- | Explicit successor assembly map on Scott numerals.
scottSuccMap :: AsmMap CombTerm CApp Nat (:~:) (NatRealRel (CComb CK) (CComb CJ)) Nat (:~:) (NatRealRel (CComb CK) (CComb CJ)) Succ
scottSuccMap = trackedNatToAsmMap (natSuccessor @(CComb CK) (CComb CJ))

-- | Relational-graph successor morphism on Scott numerals.
scottSuccMor ::
    AsmMor
        CombTerm
        CApp
        Nat
        (:~:)
        (NatRealRel (CComb CK) (CComb CJ))
        Nat
        (:~:)
        (NatRealRel (CComb CK) (CComb CJ))
        (FunGraph Nat Nat (:~:) Succ)
scottSuccMor = funToAsmMor scottNatAsm (\n -> Reveal (Succ n) Refl) scottSuccMap

-- | Test 1: Nat assembly inhabitation, composition, identity, and unit/assoc laws.
testNatAssembly :: Bool
testNatAssembly =
    case natAssembly (CComb CK) (CComb CJ) of
        MkNatAssembly inh _ -> case inh Zero of
            Pair r0 _ -> case inh (Succ (Succ Zero)) of
                Pair r2 _ -> case natIdentity @(CComb CK) @(CComb CJ) of
                    MkTrackedNatMap tId _ -> case natSuccessor @(CComb CK) (CComb CJ) of
                        MkTrackedNatMap tSucc _ -> case composeNatMaps (natSuccessor @(CComb CK) (CComb CJ)) (natSuccessor @(CComb CK) (CComb CJ)) of
                            MkTrackedNatMap tSucc2 _ -> case natMapLeftUnit @Succ @Zero of
                                Refl -> case natMapRightUnit @Succ @Zero of
                                    Refl -> case natMapAssociative @Succ @Succ @Succ @Zero of
                                        Refl ->
                                            r0 == CComb CK
                                                && r2 == CApp (CComb CJ) (CApp (CComb CJ) (CComb CK))
                                                && tId == CComb CI
                                                && tSucc == CComb CJ
                                                && tSucc2 == CApp (CApp (CComb CB) (CComb CJ)) (CComb CJ)

-- | Test 2: Modesty of Scott numerals and non-modesty of degenerate CI successor.
testNatModesty :: Bool
testNatModesty =
    case scottNatIsModest of
        MkIsModest modS ->
            case modS (Succ Zero) (Succ Zero) (numeralC (CComb CK) (CComb CJ) (Succ Zero)) (MkNatRealRel CCRefl) (MkNatRealRel CCRefl) of
                Refl ->
                    let notMod :: IsModest CombTerm Nat (:~:) (NatRealRel (CComb CK) (CComb CI)) -> Void
                        notMod = degenerateNatNotModest (CComb CK)
                     in seq notMod True

-- | Test 3: Category laws on relational-graph assembly morphisms.
testCategoryLaws :: Bool
testCategoryLaws =
    let idN = idAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        succ2 = compAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottSuccMor scottSuccMor
     in case asmMorIdLeft discreteSetoid discreteSetoid scottSuccMor of
            MkAsmMorEq eqL -> case asmMorIdRight discreteSetoid scottSuccMor of
                MkAsmMorEq eqR -> case asmMorAssoc discreteSetoid scottSuccMor scottSuccMor scottSuccMor of
                    MkAsmMorEq eqA ->
                        case eqL Zero (Succ Zero) (Succ Zero) (MkCompRel (Succ Zero) (MkFunGraph Refl) Refl) (MkFunGraph Refl) of
                            Refl -> case eqR Zero (Succ Zero) (Succ Zero) (MkCompRel Zero Refl (MkFunGraph Refl)) (MkFunGraph Refl) of
                                Refl ->
                                    case eqA
                                        Zero
                                        (Succ (Succ (Succ Zero)))
                                        (Succ (Succ (Succ Zero)))
                                        (MkCompRel (Succ (Succ Zero)) (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkFunGraph Refl)) (MkFunGraph Refl))
                                        (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkCompRel (Succ (Succ Zero)) (MkFunGraph Refl) (MkFunGraph Refl))) of
                                        Refl -> case morTracked idN of
                                            MkExists rId _ -> case morTracked succ2 of
                                                MkExists rComp _ ->
                                                    rId == cI && rComp == CApp (CApp cS (CApp cK (CComb CJ))) (CComb CJ)

-- | Test 4: Terminal object, binary products, equalizers, and pullbacks in Asm(CombTerm).
testFiniteLimits :: Bool
testFiniteLimits =
    let uAsm = unitAssembly (CComb CK)
        bangN = bangAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        bangUniq = bangAsmUnique @Nat @(BangGr Nat) @(BangGr Nat)
        pAsm = prodAssembly (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatAsm
        fstN = fstAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        sndN = sndAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        idN = idAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        diag = pairAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatAsm idN scottSuccMor
        betaF :: AsmMorEq Nat Nat (:~:) (CompRel (PairGr Nat Nat Nat (:~:) (FunGraph Nat Nat (:~:) Succ)) (FstGr Nat Nat (:~:))) (:~:)
        betaF = prodBetaFst discreteSetoid discreteSetoid idN
        betaS :: AsmMorEq Nat Nat (:~:) (CompRel (PairGr Nat Nat Nat (:~:) (FunGraph Nat Nat (:~:) Succ)) (SndGr Nat Nat (:~:))) (FunGraph Nat Nat (:~:) Succ)
        betaS = prodBetaSnd discreteSetoid discreteSetoid scottSuccMor
        pUniq = prodUnique discreteSetoid discreteSetoid betaF betaS
        eqObjAsm = eqAssembly scottNatAsm
        eqInc = eqInclAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        eqFork = eqForks discreteSetoid discreteSetoid scottSuccMor scottSuccMor
        eqSelf =
            eqFactorAsmMor
                scottSuccMor
                scottSuccMor
                idN
                (MkAsmMorEq (\_ _ _ (MkCompRel _ Refl (MkFunGraph e1)) (MkCompRel _ Refl (MkFunGraph e2)) -> case e1 of Refl -> e2))
        eBeta = eqBeta discreteSetoid discreteSetoid idN
        eUniq = eqUnique discreteSetoid eBeta
        pbObjAsm = pbAssembly (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatAsm
        pbF = pbFstAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        pbS = pbSndAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        pbSq = pbSquare discreteSetoid discreteSetoid scottSuccMor scottSuccMor
        pbSelf =
            pbFactorAsmMor
                (CComb CK)
                (CComb CS)
                combTermIsCombinatoryAlgebra
                scottNatAsm
                scottNatAsm
                scottSuccMor
                scottSuccMor
                idN
                idN
                (MkAsmMorEq (\_ _ _ (MkCompRel _ Refl (MkFunGraph e1)) (MkCompRel _ Refl (MkFunGraph e2)) -> case e1 of Refl -> e2))
        pbB1 = pbBeta1 discreteSetoid discreteSetoid idN
        pbB2 = pbBeta2 discreteSetoid discreteSetoid idN
        pbU = pbUnique discreteSetoid discreteSetoid pbB1 pbB2
     in case betaF of
            MkAsmMorEq eqFst -> case betaS of
                MkAsmMorEq eqSnd ->
                    case eqFst Zero Zero Zero (MkCompRel (MkAsmPair Zero (Succ Zero)) (MkPairGr Refl (MkFunGraph Refl)) (MkFstGr Refl)) Refl of
                        Refl ->
                            case eqSnd Zero (Succ Zero) (Succ Zero) (MkCompRel (MkAsmPair Zero (Succ Zero)) (MkPairGr Refl (MkFunGraph Refl)) (MkSndGr Refl)) (MkFunGraph Refl) of
                                Refl -> case asmInhabited uAsm MkAsmUnit of
                                    MkExists ru _ -> case asmInhabited pAsm (MkAsmPair Zero (Succ Zero)) of
                                        MkExists _ _ -> case morTotal eqSelf Zero of
                                            MkExists e0 _ -> case asmInhabited eqObjAsm e0 of
                                                MkExists _ _ -> case morTotal pbSelf Zero of
                                                    MkExists pb0 _ -> case asmInhabited pbObjAsm pb0 of
                                                        MkExists _ _ -> case morTracked bangN of
                                                            MkExists rBang _ -> case morTracked fstN of
                                                                MkExists _ _ -> case morTracked sndN of
                                                                    MkExists _ _ -> case morTracked diag of
                                                                        MkExists _ _ -> case morTracked eqInc of
                                                                            MkExists rInc _ -> case morTracked pbF of
                                                                                MkExists _ _ -> case morTracked pbS of
                                                                                    MkExists _ _ ->
                                                                                        seq
                                                                                            bangUniq
                                                                                            ( seq
                                                                                                pUniq
                                                                                                ( seq
                                                                                                    eqFork
                                                                                                    ( seq
                                                                                                        eUniq
                                                                                                        ( seq
                                                                                                            pbSq
                                                                                                            (seq pbU (ru == cK && rBang == cI && rInc == cI))
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                            )

-- | Test 5: Modest sets, Mod(A) ≃ PER(A) round-trips, PER morphisms, and System F IntersectPER.
testModestAndPER :: Bool
testModestAndPER =
    let natPER = modestToIsPER scottNatAsm scottNatIsModest
        domAsm = perDomAssembly natPER
        domMod = perDomIsModest natPER
        toPer = modToPerMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatIsModest
        fromPer = perToModMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatIsModest
        rt1 = modPerRoundTrip1 discreteSetoid scottNatIsModest
        rt2 = modPerRoundTrip2 scottNatAsm scottNatIsModest
        per00 = MkModestPER Zero (MkNatRealRel CCRefl) (MkNatRealRel CCRefl)
        per11 = MkModestPER (Succ Zero) (MkNatRealRel CCRefl) (MkNatRealRel CCRefl)
        rtPer = perRoundTripFrom natPER (perRoundTripTo natPER (CComb CK) (CComb CK) per00)
        succPERMap ::
            PERMap
                CombTerm
                CApp
                (ModestPER CombTerm Nat (NatRealRel (CComb CK) (CComb CJ)))
                (ModestPER CombTerm Nat (NatRealRel (CComb CK) (CComb CJ)))
                (CComb CJ)
        succPERMap =
            MkPERMap
                ( \_ _ mp -> case mp of
                    MkModestPER n m1 m2 -> case m1 of
                        MkNatRealRel p1 -> case m2 of
                            MkNatRealRel p2 ->
                                MkModestPER (Succ n) (MkNatRealRel (combConvAppR (CComb CJ) p1)) (MkNatRealRel (combConvAppR (CComb CJ) p2))
                )
        succPERMor = perMapToAsmMor combTermIsCombinatoryAlgebra natPER (CComb CJ) succPERMap
        uMod = unitIsModest @CombTerm
        pMod = prodIsModest (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatIsModest scottNatIsModest
        eMod =
            eqIsModest
                @CombTerm
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(FunGraph Nat Nat (:~:) Succ)
                @(FunGraph Nat Nat (:~:) Succ)
                scottNatIsModest
        pbMod = pbIsModest (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatIsModest scottNatIsModest
        iPER = intersectIsPER @CombTerm @CombConv @(PolyIdBody CombTerm CApp) (\p -> arrowIsPER combTermIsCombinatoryAlgebra p p)
     in case polyIdPER (CComb CK) combTermIsCombinatoryAlgebra of
            MkIntersectPER runPolyId -> case runPolyId natPER of
                MkArrowPER idAtNat -> case idAtNat (CApp (CComb CJ) (CComb CK)) (CApp (CComb CJ) (CComb CK)) per11 of
                    MkModestPER nId _ _ -> case churchTruePER combTermIsCombinatoryAlgebra of
                        MkIntersectPER runTrue -> case runTrue natPER of
                            MkArrowPER trueAtNat -> case trueAtNat (CComb CK) (CComb CK) per00 of
                                MkArrowPER true0 -> case true0 (CApp (CComb CJ) (CComb CK)) (CApp (CComb CJ) (CComb CK)) per11 of
                                    MkModestPER nTrue _ _ -> case churchFalsePER (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra of
                                        MkIntersectPER runFalse -> case runFalse natPER of
                                            MkArrowPER falseAtNat -> case falseAtNat (CComb CK) (CComb CK) per00 of
                                                MkArrowPER false0 -> case false0 (CApp (CComb CJ) (CComb CK)) (CApp (CComb CJ) (CComb CK)) per11 of
                                                    MkModestPER nFalse _ _ -> case morTracked toPer of
                                                        MkExists rTo _ -> case morTracked fromPer of
                                                            MkExists rFrom _ -> case morTracked succPERMor of
                                                                MkExists rPerSucc _ ->
                                                                    seq
                                                                        domAsm
                                                                        ( seq
                                                                            domMod
                                                                            ( seq
                                                                                rt1
                                                                                ( seq
                                                                                    rt2
                                                                                    ( seq
                                                                                        rtPer
                                                                                        ( seq
                                                                                            uMod
                                                                                            ( seq
                                                                                                pMod
                                                                                                ( seq
                                                                                                    eMod
                                                                                                    ( seq
                                                                                                        pbMod
                                                                                                        ( seq
                                                                                                            iPER
                                                                                                            ( rTo == cI
                                                                                                                && rFrom == cI
                                                                                                                && rPerSucc == CComb CJ
                                                                                                                && nId == Succ Zero
                                                                                                                && nTrue == Zero
                                                                                                                && nFalse == Succ Zero
                                                                                                            )
                                                                                                        )
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )

-- | Test 6: Exponentials (ExpAsm and unrestricted ModExp CCC with eval, curry, beta, eta).
testExponentials :: Bool
testExponentials =
    let genExp = expAssembly (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        genMod = expAsmIsModest combTermIsCombinatoryAlgebra scottNatAsm scottNatIsModest
        mExpAsm = modExpAssembly combTermIsCombinatoryAlgebra scottNatAsm scottNatIsModest
        mExpMod = modExpIsModest combTermIsCombinatoryAlgebra scottNatIsModest
        evMor = evalModExpMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatAsm
        fstN = fstAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        curriedFst = curryModExpMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottNatAsm scottNatAsm scottNatIsModest fstN
        idN = idAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        curriedTimesId = prodMapAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra mExpAsm scottNatAsm curriedFst idN
        betaEq = modExpBeta combTermIsCombinatoryAlgebra scottNatAsm scottNatIsModest
        etaEq = modExpEta combTermIsCombinatoryAlgebra discreteSetoid discreteSetoid scottNatIsModest fstN betaEq
     in case morTotal curriedFst (Succ Zero) of
            MkExists fn1 gc1 -> case morTotal evMor (MkAsmPair fn1 Zero) of
                MkExists res gev -> case betaEq of
                    MkAsmMorEq runBeta ->
                        case runBeta (MkAsmPair (Succ Zero) Zero) res (Succ Zero) (MkCompRel (MkAsmPair fn1 Zero) (MkProdMapGr gc1 Refl) gev) (MkFstGr Refl) of
                            Refl ->
                                seq
                                    genExp
                                    ( seq
                                        genMod
                                        ( seq
                                            mExpMod
                                            ( seq
                                                curriedTimesId
                                                (seq etaEq (res == Succ Zero))
                                            )
                                        )
                                    )

-- | Test 7: Longley's induced assembly functors for Slice 14b compilers (including Iota).
testAssemblyFunctors :: Bool
testAssemblyFunctors =
    let loweredNat = skLoweringAsmObj scottNatAsm
        loweredSucc = skLoweringAsmMor scottSuccMor
        loweredSucc2 = skLoweringAsmMor (compAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm scottSuccMor scottSuccMor)
        fId = asmFunctorId discreteSetoid
        fComp = asmFunctorComp discreteSetoid loweredSucc2
        unitNat = skLoweringAsmUnit scottNatAsm
        natSK = natSKGenAssembly (CComb CK) (CComb CJ)
        counitNat = skLoweringAsmCounit natSK
        inclNat = skInclusionAsmObj natSK
        preNat = skPreimageAsmObj natSK
        natTr = asmLeNatTrans combTermIsCombinatoryAlgebra skInclusion skInclusionLePreimage natSK
        natSq = asmLeNaturality discreteSetoid discreteSetoid scottSuccMor
        idTo = asmIdTo (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        idFrom = asmIdFrom (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra scottNatAsm
        pUnitTo = asmPreservesUnitTo @CombTerm @CombTerm (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        pUnitFrom = asmPreservesUnitFrom (CComb CK) (CComb CK) skIsCombinatoryAlgebra skLowering
        pProdTo = asmPreservesProdTo (CComb CK) (CComb CS) (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra skIsCombinatoryAlgebra skLowering scottNatAsm scottNatAsm
        pProdFrom = asmPreservesProdFrom (CComb CK) (CComb CS) (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra skIsCombinatoryAlgebra skLowering scottNatAsm scottNatAsm
        pEqTo =
            asmPreservesEqTo
                @CombTerm
                @CombTerm
                @CApp
                @CombConv
                @SKEq
                @SKEq
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(FunGraph Nat Nat (:~:) Succ)
                @(FunGraph Nat Nat (:~:) Succ)
                (CComb CK)
                (CComb CS)
                skIsCombinatoryAlgebra
                scottNatAsm
        pEqFrom =
            asmPreservesEqFrom
                @CombTerm
                @CombTerm
                @CApp
                @CombConv
                @SKEq
                @SKEq
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(FunGraph Nat Nat (:~:) Succ)
                @(FunGraph Nat Nat (:~:) Succ)
                (CComb CK)
                (CComb CS)
                skIsCombinatoryAlgebra
                scottNatAsm
        pPbTo =
            asmPreservesPbTo
                @CombTerm
                @CombTerm
                @CApp
                @CombConv
                @CApp
                @SKEq
                @SKEq
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(FunGraph Nat Nat (:~:) Succ)
                @(FunGraph Nat Nat (:~:) Succ)
                (CComb CK)
                (CComb CS)
                (CComb CK)
                (CComb CS)
                combTermIsCombinatoryAlgebra
                skIsCombinatoryAlgebra
                skLowering
                scottNatAsm
                scottNatAsm
        pPbFrom =
            asmPreservesPbFrom
                @CombTerm
                @CombTerm
                @CApp
                @CombConv
                @CApp
                @SKEq
                @SKEq
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(NatRealRel (CComb CK) (CComb CJ))
                @Nat
                @(:~:)
                @(FunGraph Nat Nat (:~:) Succ)
                @(FunGraph Nat Nat (:~:) Succ)
                (CComb CK)
                (CComb CS)
                (CComb CK)
                (CComb CS)
                combTermIsCombinatoryAlgebra
                skIsCombinatoryAlgebra
                skLowering
                scottNatAsm
                scottNatAsm
        iotaNat = skToIotaAsmObj loweredNat
        iotaSucc = skToIotaAsmMor loweredSucc
     in case morTracked loweredSucc of
            MkExists rLow _ -> case morTracked iotaSucc of
                MkExists rIota _ -> case morTracked unitNat of
                    MkExists rUnit _ -> case morTracked counitNat of
                        MkExists rCounit _ -> case morTracked natTr of
                            MkExists rNatTr _ ->
                                seq
                                    fId
                                    ( seq
                                        fComp
                                        ( seq
                                            natSq
                                            ( seq
                                                inclNat
                                                ( seq
                                                    preNat
                                                    ( seq
                                                        idTo
                                                        ( seq
                                                            idFrom
                                                            ( seq
                                                                pUnitTo
                                                                ( seq
                                                                    pUnitFrom
                                                                    ( seq
                                                                        pProdTo
                                                                        ( seq
                                                                            pProdFrom
                                                                            ( seq
                                                                                pEqTo
                                                                                ( seq
                                                                                    pEqFrom
                                                                                    ( seq
                                                                                        pPbTo
                                                                                        ( seq
                                                                                            pPbFrom
                                                                                            ( seq
                                                                                                iotaNat
                                                                                                ( rLow == CApp cI (CComb CJ)
                                                                                                    && rIota == IApp (iotaOp CI) (skToIota (lowerToSK rLow))
                                                                                                    && rUnit == cI
                                                                                                    && rCounit == cI
                                                                                                    && rNatTr == CComb CI
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )

-- | Slice 14d and 14g assembly test suite.
assemblyTests :: List (Tuple2 String Bool)
assemblyTests =
    [ ("nat assembly inhabitation, trackers, and laws", testNatAssembly)
    , ("nat modesty (Scott K/J) and non-modesty (degenerate CI)", testNatModesty)
    , ("general assembly category laws (id, comp, assoc)", testCategoryLaws)
    , ("finite limits in Asm(CombTerm) (terminal, products, equalizers, pullbacks)", testFiniteLimits)
    , ("modest sets, Mod(A) ~= PER(A), PER maps, and System F IntersectPER", testModestAndPER)
    , ("exponentials: ExpAsm and ModExp CCC (eval, curry, beta, eta)", testExponentials)
    , ("Longley assembly functors for Slice 14b compilers (SK lowering and Iota)", testAssemblyFunctors)
    ]

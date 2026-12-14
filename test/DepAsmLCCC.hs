{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime verification tests for the locally cartesian closed structure of
@Asm(A)@ ("Data.Realizability.Assembly.LCCC.Dependent") and its subobject
Heyting hyperdoctrine and realizability tripos equivalence
("Data.Realizability.Assembly.RegSub.Dependent"), instantiated across the
combinator term algebra, the @{S, K}@ algebra, and the Barker Iota algebra.
-}
module DepAsmLCCC (
    asmLCCCTests,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (iotaIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Lowering.Dependent (skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Combinator.Iota.Dependent (iotaOp)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (
    funToAsmMor,
    idAsmMor,
    selfAssembly,
 )
import Data.Realizability.Assembly.LCCC.Dependent (
    AsmLCCC (..),
    AsmPbFstGr (..),
    AsmPbReal (..),
    AsmPbSndGr (..),
    AsmPiEq (..),
    AsmPiLamGr (..),
    AsmPiReal (..),
    AsmSet (..),
    AsmSetMor (..),
    AsmSliceIso (..),
    AsmSliceMor (..),
    AsmSliceObj (..),
    BCSigmaFwdGr (..),
    SomeAsmVal (..),
    asmBeckChevalleyPi,
    asmBeckChevalleySigma,
    asmIsLCCC,
    asmMorToSetMor,
    asmPiBeta,
    asmPiComp,
    asmPiCounitNat,
    asmPiEta,
    asmPiEval,
    asmPiId,
    asmPiLam,
    asmPiMor,
    asmPiObj,
    asmPiTriangle1,
    asmPiTriangle2,
    asmPiUnit,
    asmPiUnitNat,
    asmReidxComp,
    asmReidxCong,
    asmReidxId,
    asmReidxMor,
    asmReidxObj,
    asmSetMorDom,
    asmSetToRTObj,
    asmSigmaAdjBeta,
    asmSigmaAdjEta,
    asmSigmaComp,
    asmSigmaCounit,
    asmSigmaCounitNat,
    asmSigmaId,
    asmSigmaMor,
    asmSigmaObj,
    asmSigmaTranspose,
    asmSigmaTriangle1,
    asmSigmaTriangle2,
    asmSigmaUnit,
    asmSigmaUnitNat,
    asmSliceAssoc,
    asmSliceEqRefl,
    asmSliceIdLeft,
    asmSliceIdRight,
    assemblyToAsmSet,
    compAsmSliceMor,
    idAsmSetMor,
    idAsmSliceMor,
 )
import Data.Realizability.Assembly.Nat.Dependent (
    natGenAssembly,
    natSuccessor,
    trackedNatToAsmMap,
 )
import Data.Realizability.Assembly.RegSub.Dependent (
    AsmEqualizerPred (..),
    AsmPred,
    AsmRegEpiWitness (..),
    AsmSubReal (..),
    CodiscFunGr (..),
    CodiscReal (..),
    ForallToPiGr (..),
    IsRegMonoPred (..),
    PAEntails (..),
    PAExists (..),
    PAForall (..),
    PiToForallGr (..),
    SatAsmPred (..),
    SubEntails (..),
    SubEquiv (..),
    SubForall (..),
    SubReidx (..),
    SubTop (..),
    asmEqualizerIsRegMono,
    asmHeytingPrealg,
    asmImFactorEq,
    asmImIncl,
    asmImObj,
    asmPiSubIso,
    asmRegEpiFactor,
    asmRegEpiSurj,
    asmRegMonoPreservedForall,
    asmRegMonoStableReidx,
    asmSubIncl,
    asmSubInclIsMono,
    asmSubObj,
    codiscreteAsmMor,
    codiscreteAsmSet,
    paRefl,
    paToSubEntails,
    paTrans,
    satAsmPredIntro,
    sliceMorToSubEntails,
    subAndIntro,
    subAndProj1,
    subAndProj2,
    subBeckChevalleyExists,
    subBeckChevalleyForall,
    subBotElim,
    subCodiscreteExistsEquivPA,
    subCodiscreteForallEquivPA,
    subEntailsToSliceMor,
    subExistsAdjLR,
    subExistsAdjRL,
    subExistsMono,
    subExistsUnit,
    subExistsViaImEquiv,
    subForallAdjLR,
    subForallAdjRL,
    subForallCounit,
    subForallIntro,
    subForallMono,
    subFrobenius,
    subImpEval,
    subImpIntro,
    subOrElim,
    subOrInl,
    subOrInr,
    subRefl,
    subReidxAnd,
    subReidxBot,
    subReidxComp,
    subReidxId,
    subReidxImp,
    subReidxMono,
    subReidxOr,
    subReidxTop,
    subToPAEntails,
    subTopIntro,
    subTrans,
 )
import Data.Realizability.Topos.Limits.Dependent (
    PairOps (..),
    RTPair (..),
    SatPred (..),
    mkPairOps,
 )
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

-- ---------------------------------------------------------------------------
-- Shared test functions and predicates
-- ---------------------------------------------------------------------------

-- | Test predicate @n == Zero@ on 'Nat'.
natIsZero :: Nat -> Bool
natIsZero Zero = True
natIsZero (Succ _) = False

-- | Apply a combinator to two arguments and reveal the result.
apply2CA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    IsCombinatoryAlgebra a app k s eqv ->
    foreach (f :: a) (x :: a) (y :: a) ->
    Inspect (app (app f x) y)
apply2CA ca f x y = case caApply ca f x of
    Reveal fx Refl -> caApply ca fx y

-- | @P(A)@-valued predicate on 'Nat' selecting @Zero@.
type IsZeroPred :: forall (a :: Type) -> AsmPred a Nat
data IsZeroPred a n r where
    MkIsZeroPred :: forall (a :: Type) {n :: Nat} {r :: a}. n :~: Zero -> IsZeroPred a n r

-- | @P(A)@-valued predicate on 'Nat' selecting successors @Succ m@.
type IsSuccPred :: forall (a :: Type) -> AsmPred a Nat
data IsSuccPred a n r where
    MkIsSuccPred :: forall (a :: Type) {m :: Nat} {n :: Nat} {r :: a}. n :~: Succ m -> IsSuccPred a n r

-- | @P(A)@-valued predicate on 'Bool' selecting @True@.
type IsTruePred :: forall (a :: Type) -> AsmPred a Bool
data IsTruePred a b r where
    MkIsTruePred :: forall (a :: Type) {b :: Bool} {r :: a}. b :~: True -> IsTruePred a b r

-- ---------------------------------------------------------------------------
-- 1. Locally cartesian closed structure: slices, f*, Sigma_f -| f* -| Pi_f
-- ---------------------------------------------------------------------------

-- | Exercise slice laws, f*, Sigma_f -| f*, f* -| Pi_f, and asmIsLCCC for any PCA.
checkLCCCForCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkLCCCForCA k s ca =
    let selfRaw = selfAssembly ca
        selfAsm = assemblyToAsmSet selfRaw
        selfMor = asmMorToSetMor (idAsmMor k s ca selfRaw) selfRaw selfRaw
        selfRT = asmSetToRTObj k s ca selfAsm
        codNat = codiscreteAsmSet @a @eqv @Nat
        codBool = codiscreteAsmSet @a @eqv @Bool
        morSucc = codiscreteAsmMor @a @app @eqv @Nat @Nat @Succ k s ca
        morF = codiscreteAsmMor @a @app @eqv @Nat @Bool @natIsZero k s ca
        idNat = idAsmSetMor k s ca codNat
        idBool = idAsmSetMor k s ca codBool
        -- Slice objects and morphisms
        slE = MkAsmSliceObj morSucc
        slIdN = MkAsmSliceObj idNat
        slD = MkAsmSliceObj idBool
        idSlE = idAsmSliceMor k s ca slE
        idSlD = idAsmSliceMor k s ca slD
        compSlE = compAsmSliceMor k s ca idSlE idSlE
        lawIdL = asmSliceIdLeft idSlE
        lawIdR = asmSliceIdRight idSlE
        lawAssoc = asmSliceAssoc k s ca idSlE idSlE idSlE
        -- Reindexing f*
        reidxD = asmReidxObj k s ca morF slD
        reidxIdMor = asmReidxMor k s ca morF idSlD
        reidxIdLaw = asmReidxId codBool codNat
        reidxCompLaw = asmReidxComp k s ca morF idSlD idSlD
        reidxCongLaw = asmReidxCong k s ca codNat (asmSliceEqRefl idSlD)
        -- Left adjoint Sigma_f -| f*
        sigE = asmSigmaObj k s ca morF slE
        sigIdMor = asmSigmaMor k s ca morF idSlE
        sigIdLaw = asmSigmaId codNat
        sigCompLaw = asmSigmaComp k s ca (sliceMor idSlE) (sliceMor idSlE)
        sigUnit = asmSigmaUnit k s ca morF slE
        sigCounit = asmSigmaCounit k s ca morF slD
        sigTr = asmSigmaTranspose k s ca morF reidxD sigCounit
        sigBeta = asmSigmaAdjBeta (sliceMor sigCounit)
        sigEta = asmSigmaAdjEta sigUnit (asmSetMorDom (asmSigmaObj k s ca morF slE |> sliceProj)) codNat
        sigUNat = asmSigmaUnitNat idSlE
        sigCNat = asmSigmaCounitNat k s ca (sliceMor idSlD)
        sigTri1 = asmSigmaTriangle1 codNat
        sigTri2 = asmSigmaTriangle2 codBool codNat
        -- Right adjoint f* -| Pi_f
        piE = asmPiObj k s ca morF slE
        piIdMor = asmPiMor k s ca morF idSlE
        piIdLaw = asmPiId k s ca morF slE
        piCompLaw = asmPiComp k s ca morF idSlE idSlE
        piEv = asmPiEval k s ca morF slE
        piUnitD = asmPiUnit k s ca morF slD
        piLamId = asmPiLam k s ca morF slD reidxD (idAsmSliceMor k s ca reidxD)
        piBetaLaw = asmPiBeta k s ca morF idBool (idAsmSliceMor k s ca reidxD)
        piEtaLaw = asmPiEta k s ca morF (sliceProj reidxD) piLamId
        piUNat = asmPiUnitNat k s ca morF idSlD
        piCNat = asmPiCounitNat k s ca morF idSlE
        piTri1 = asmPiTriangle1 k s ca morF slD
        piTri2 = asmPiTriangle2 k s ca morF slE
        lccc = asmIsLCCC k s ca
        -- Runtime check on asmPiUnit: evaluate unit at True and inspect section at Zero
        okPiRuntime = case piUnitD of
            MkAsmSliceMor _ _ (MkAsmSetMor _ _ hTotU _ _ tU hTrU) _ ->
                let rTrue :: CodiscReal a Bool True k
                    rTrue = MkCodiscReal
                 in case hTotU k rTrue of
                        MkSomeAsmVal gU@(MkAsmPiLamGr Refl (MkAsmPiEq Refl _ _)) -> case caApply ca tU k of
                            Reveal _ Refl -> case hTrU k rTrue gU of
                                MkAsmPiReal _ hTotSec hSec _ _ -> case hTotSec k MkCodiscReal (MkCodiscFunGr Refl :: CodiscFunGr Nat Bool natIsZero Zero True) of
                                    MkSomeAsmVal sw -> case hSec k MkCodiscReal (MkCodiscFunGr Refl) sw of
                                        MkAsmPbSndGr Refl -> True
        okLCCC = case lccc of
            MkAsmLCCC _ _ _ _ _ _ _ _ _ _ _ _ -> True
     in case (selfMor, selfRT, slIdN, compSlE, lawIdL, lawIdR, lawAssoc, reidxIdMor, reidxIdLaw, reidxCompLaw, reidxCongLaw, sigE, sigIdMor, sigIdLaw, sigCompLaw, sigTr, sigBeta, sigEta, sigUNat, sigCNat, sigTri1, sigTri2, piE, piIdMor, piIdLaw, piCompLaw, piEv, piBetaLaw, piEtaLaw, piUNat, piCNat, piTri1, piTri2) of
            _ -> okPiRuntime && okLCCC
  where
    (|>) :: x -> (x -> y) -> y
    x |> f = f x
    sliceProj ::
        forall (j :: Type) (eqJ :: j -> j -> Type) (relJ :: j -> a -> Type) (e :: Type) (eqE :: e -> e -> Type) (relE :: e -> a -> Type) (grP :: e -> j -> Type).
        AsmSliceObj a app eqv j eqJ relJ e eqE relE grP ->
        AsmSetMor a app eqv e eqE relE j eqJ relJ grP
    sliceProj (MkAsmSliceObj p) = p

-- | Verify LCCC adjoints across MicroHs, {S, K}, and Iota, plus retained Assembly bridge.
testAsmLCCCAdjoints :: Bool
testAsmLCCCAdjoints =
    let natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natSet = assemblyToAsmSet natAsm
        succAsm = funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ)))
        succSet = asmMorToSetMor succAsm natAsm natAsm
        okBridge = case (natSet, succSet) of
            (MkAsmSet _ _ _ _ _, MkAsmSetMor _ _ _ _ _ _ _) -> True
     in okBridge
            && checkLCCCForCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
            && checkLCCCForCA (CComb CK) (CComb CS) skIsCombinatoryAlgebra
            && checkLCCCForCA (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- ---------------------------------------------------------------------------
-- 2. Beck-Chevalley isomorphisms for Sigma and Pi
-- ---------------------------------------------------------------------------

-- | Exercise Sigma and Pi Beck-Chevalley isomorphisms for any PCA.
checkBCForCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkBCForCA k s ca =
    let morF = codiscreteAsmMor @a @app @eqv @Nat @Bool @natIsZero k s ca
        morG = codiscreteAsmMor @a @app @eqv @Nat @Bool @natIsZero k s ca
        slE = MkAsmSliceObj (codiscreteAsmMor @a @app @eqv @Nat @Nat @Succ k s ca)
        bcSig = asmBeckChevalleySigma k s ca morF morG slE
        bcPi = asmBeckChevalleyPi k s ca morF morG slE
        okSig = case bcSig of
            MkAsmSliceIso (MkAsmSliceMor _ _ (MkAsmSetMor _ _ hTot _ _ tFwd _) _) (MkAsmSliceMor _ _ (MkAsmSetMor _ _ _ _ _ _ _) _) _ _ ->
                case mkPairOps k s ca of
                    MkPairOps _ _ _ _ _ _ pp _ _ -> case apply2CA ca pp k k of
                        Reveal pk Refl -> case apply2CA ca pp k pk of
                            Reveal pkk Refl ->
                                let rPb1 :: AsmPbReal a app k s Nat (CodiscReal a Nat) (RTPair Nat Nat) (AsmPbReal a app k s Nat (CodiscReal a Nat) Nat (CodiscReal a Nat) Bool (CodiscFunGr Nat Bool natIsZero) (CodiscFunGr Nat Bool natIsZero)) Nat (CodiscFunGr Nat Nat Succ) (AsmPbFstGr Nat Nat (:~:)) (MkRTPair Zero (MkRTPair (Succ Zero) (Succ Zero))) pkk
                                    rPb1 = MkAsmPbReal MkCodiscReal (MkAsmPbReal MkCodiscReal MkCodiscReal (MkCodiscFunGr Refl) (MkCodiscFunGr Refl)) (MkCodiscFunGr Refl) (MkAsmPbFstGr Refl)
                                 in case hTot pkk rPb1 of
                                        MkSomeAsmVal (MkBCSigmaFwdGr Refl Refl) -> case caApply ca tFwd pkk of
                                            Reveal _ Refl -> True
        okPi = case bcPi of
            MkAsmSliceIso (MkAsmSliceMor _ _ (MkAsmSetMor _ _ _ _ _ _ _) _) (MkAsmSliceMor _ _ (MkAsmSetMor _ _ _ _ _ _ _) _) _ _ -> True
     in okSig && okPi

-- | Verify Sigma and Pi Beck-Chevalley across MicroHs, {S, K}, and Iota.
testAsmLCCCBeckChevalley :: Bool
testAsmLCCCBeckChevalley =
    checkBCForCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        && checkBCForCA (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        && checkBCForCA (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- ---------------------------------------------------------------------------
-- 3. Subobject Heyting hyperdoctrine, regular monos, regular image, Pi_f = Forall_f
-- ---------------------------------------------------------------------------

-- | Exercise Sub_(Asm(A)) Heyting algebra, f*, Exists_f, Forall_f = Pi_f, Frobenius, BC, and RegMono.
checkRegSubForCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkRegSubForCA k s ca =
    let codNat = codiscreteAsmSet @a @eqv @Nat
        codBool = codiscreteAsmSet @a @eqv @Bool
        morF = codiscreteAsmMor @a @app @eqv @Nat @Bool @natIsZero k s ca
        morG = codiscreteAsmMor @a @app @eqv @Nat @Bool @natIsZero k s ca
        -- Sub-assembly, inclusion, and monomorphism
        subZ = asmSubObj @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca codNat
        inclZ = asmSubIncl @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca codNat
        monoZ = asmSubInclIsMono @a @app @eqv @k @s @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) codNat
        -- Heyting prealgebra
        heyt = asmHeytingPrealg k s ca codNat
        topZ = subTopIntro @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca codNat
        botZ = subBotElim @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca
        andSelf = subAndIntro k s ca codNat (subRefl @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca) (subRefl k s ca)
        andBack = subTrans k s ca andSelf (subAndProj1 k s ca codNat)
        andBack2 = subTrans k s ca andSelf (subAndProj2 k s ca codNat)
        orInl = subOrInl @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) @(IsSuccPred a) k s ca codNat
        orInr = subOrInr @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) @(IsSuccPred a) k s ca codNat
        orToTop = subOrElim k s ca codNat (subTopIntro k s ca codNat) (subTopIntro k s ca codNat)
        orLRT = subTrans k s ca orInl orToTop
        orRRT = subTrans k s ca orInr orToTop
        impRefl = subImpIntro k s ca codNat (subAndProj2 @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(SubTop a Nat) @(IsZeroPred a) k s ca codNat)
        impMp = subImpEval @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) @(IsZeroPred a) k s ca codNat
        -- Slice equivalence round-trip
        slMorZ = subEntailsToSliceMor k s ca codNat andBack
        entBack = sliceMorToSubEntails k s ca codNat slMorZ
        -- Reindexing and Heyting preservation
        reId = subReidxId @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca codNat
        morSucc = codiscreteAsmMor @a @app @eqv @Nat @Nat @Succ k s ca
        reComp =
            subTrans
                k
                s
                ca
                (case subReidxComp k s ca morSucc morF of MkSubEquiv lr _ -> lr)
                (subReidxMono k s ca morSucc (subReidxMono k s ca morF (subRefl @a @app @eqv @Bool @(:~:) @(CodiscReal a Bool) @(IsTruePred a) k s ca)))
        reMono = subReidxMono k s ca morF (subRefl @a @app @eqv @Bool @(:~:) @(CodiscReal a Bool) @(IsTruePred a) k s ca)
        reTop = subReidxTop k s ca morF
        reBot = subReidxBot @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscFunGr Nat Bool natIsZero) k s ca
        reAnd = subReidxAnd @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsTruePred a) @(SubTop a Bool) k s ca morF
        reOr = subReidxOr @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsTruePred a) @(SubTop a Bool) k s ca morF
        reImp = subReidxImp @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsTruePred a) @(SubTop a Bool) k s ca morF
        -- Regular image factorization
        imF = asmImObj k s ca morF
        imInclF = asmImIncl k s ca morF
        regEpiF = asmRegEpiFactor k s ca morF
        imEqF = asmImFactorEq morF
        -- Existential quantification Exists_f -| f*
        exUnit = subExistsUnit @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsZeroPred a) k s ca morF
        exAdjLR = subExistsAdjLR k s ca morF (subRefl k s ca)
        exAdjRL = subExistsAdjRL k s ca morF exUnit
        exMono = subExistsMono k s ca morF (subRefl @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca)
        exImEq = subExistsViaImEquiv @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsZeroPred a) k s ca morF
        -- Universal quantification f* -| Forall_f and direct LCCC isomorphism Pi_f(S_phi) =~= S_(Forall_f phi)
        allCounit = subForallCounit @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsZeroPred a) k s ca morF
        allIntro = subForallIntro k s ca morF allCounit
        allAdjLR = subForallAdjLR k s ca morF allCounit
        allAdjRL = subForallAdjRL k s ca morF (subRefl k s ca)
        allMono = subForallMono k s ca morF (subRefl @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @(IsZeroPred a) k s ca)
        piSubIso = asmPiSubIso @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(SubTop a Nat) k s ca morF
        -- Frobenius and Beck-Chevalley
        frob = subFrobenius @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(IsZeroPred a) @(IsTruePred a) k s ca morF
        bcEx = subBeckChevalleyExists @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(CodiscFunGr Nat Bool natIsZero) @(IsZeroPred a) k s ca morF morG
        bcAll = subBeckChevalleyForall @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscReal a Bool) @(CodiscFunGr Nat Bool natIsZero) @(CodiscFunGr Nat Bool natIsZero) @(IsZeroPred a) k s ca morF morG
        -- Regular monomorphism (equalizer) sub-doctrine
        eqReg = asmEqualizerIsRegMono @a @app @eqv @Nat @(:~:) @(CodiscReal a Nat) @Bool @(:~:) @(CodiscFunGr Nat Bool natIsZero) @(CodiscFunGr Nat Bool natIsZero) k s ca
        eqRegRe = asmRegMonoStableReidx k s ca (idAsmSetMor k s ca codNat) eqReg
        eqRegAll = asmRegMonoPreservedForall k s ca morF eqReg
        -- Runtime witnesses:
        -- (a) Disjunction elimination on both left (Zero) and right (Succ Zero) branches
        okOrL = case orLRT of
            MkSubEntails _ h -> case h k k MkCodiscReal (satAsmPredIntro ca codNat k (MkIsZeroPred Refl)) of
                MkSatAsmPred Refl _ _ MkSubTop -> True
        okOrR = case orRRT of
            MkSubEntails _ h -> case h k k MkCodiscReal (satAsmPredIntro ca codNat k (MkIsSuccPred Refl :: IsSuccPred a (Succ Zero) k)) of
                MkSatAsmPred Refl _ _ MkSubTop -> True
        -- (b) Slice entailment round-trip on Zero
        okSliceRT = case entBack of
            MkSubEntails _ h -> case h k k MkCodiscReal (satAsmPredIntro ca codNat k (MkIsZeroPred Refl)) of
                MkSatAsmPred Refl _ _ (MkIsZeroPred Refl) -> True
        -- (c) Effective surjectivity of regular image factorization on Zero |-> True
        okRegEpi = case regEpiF of
            MkAsmSetMor _ _ _ _ _ tEpi hTr -> case caApply ca tEpi k of
                Reveal rEpi Refl -> case asmRegEpiSurj k s ca morF rEpi (hTr k MkCodiscReal (MkCodiscFunGr Refl :: CodiscFunGr Nat Bool natIsZero Zero True)) of
                    MkAsmRegEpiWitness (MkCodiscFunGr Refl) MkCodiscReal -> True
        -- (d) Direct LCCC isomorphism Pi_f(S_Top) =~= S_(Forall_f Top): run backward then forward on True
        okPiIso = case piSubIso of
            MkAsmSliceIso (MkAsmSliceMor _ _ (MkAsmSetMor _ _ hTotF _ _ tF hTrF) _) (MkAsmSliceMor _ _ (MkAsmSetMor _ _ hTotB _ _ tB hTrB) _) _ _ ->
                case mkPairOps k s ca of
                    MkPairOps _ _ _ _ _ _ pp _ p2L -> case apply2CA ca pp k k of
                        Reveal pk Refl ->
                            let rSub :: AsmSubReal a app eqv k s Bool (:~:) (CodiscReal a Bool) (SubForall a app eqv Nat (:~:) (CodiscReal a Nat) Bool (CodiscFunGr Nat Bool natIsZero) (SubTop a Nat)) True pk
                                rSub =
                                    MkAsmSubReal
                                        MkCodiscReal
                                        ( MkSatAsmPred
                                            Refl
                                            k
                                            (p2L k k)
                                            ( MkSubForall
                                                ( \rx _ _ -> case caApply ca k rx of
                                                    Reveal krx Refl -> satAsmPredIntro ca codNat krx MkSubTop
                                                )
                                            )
                                        )
                             in case hTotB pk rSub of
                                    MkSomeAsmVal gb@(MkForallToPiGr _) -> case caApply ca tB pk of
                                        Reveal rPi Refl ->
                                            let piW = hTrB pk rSub gb
                                             in case hTotF rPi piW of
                                                    MkSomeAsmVal gf@(MkPiToForallGr Refl) -> case caApply ca tF rPi of
                                                        Reveal _ Refl -> case hTrF rPi piW gf of
                                                            MkAsmSubReal MkCodiscReal (MkSatAsmPred Refl _ _ (MkSubForall _)) -> True
        -- (e) Regular monomorphism preservation by Forall_f on equalizer of (morF, morF)
        okRegAll = case eqRegAll of
            MkIsRegMonoPred _ hU -> case caApply ca k k of
                Reveal kk Refl ->
                    let allWitness :: SatAsmPred a eqv Bool (:~:) (SubForall a app eqv Nat (:~:) (CodiscReal a Nat) Bool (CodiscFunGr Nat Bool natIsZero) (AsmEqualizerPred a eqv k Nat Bool (:~:) (CodiscFunGr Nat Bool natIsZero) (CodiscFunGr Nat Bool natIsZero))) True kk
                        allWitness =
                            satAsmPredIntro
                                ca
                                codBool
                                kk
                                ( MkSubForall
                                    ( \rx _ _ -> case caApply ca kk rx of
                                        Reveal kkrx Refl ->
                                            satAsmPredIntro ca codNat kkrx (MkAsmEqualizerPred (caK ca @rx k) (\(MkCodiscFunGr Refl) (MkCodiscFunGr Refl) -> Refl))
                                    )
                                )
                     in case hU k MkCodiscReal (MkSomeAsmVal allWitness) of
                            MkSatAsmPred Refl _ _ (MkSubForall _) -> True
        -- (f) Reindexing monotonicity on IsTruePred along natIsZero at Zero
        okReMono = case reMono of
            MkSubEntails _ h ->
                let sRe = satAsmPredIntro ca codNat k (MkSubReidx (MkCodiscFunGr Refl :: CodiscFunGr Nat Bool natIsZero Zero True) (satAsmPredIntro ca codBool k (MkIsTruePred Refl)))
                 in case h k k MkCodiscReal sRe of
                        MkSatAsmPred Refl _ _ (MkSubReidx (MkCodiscFunGr Refl) (MkSatAsmPred Refl _ _ (MkIsTruePred Refl))) -> True
     in case (subZ, inclZ, monoZ, heyt, topZ, botZ, andBack2, impRefl, impMp, reId, reComp, reTop, reBot, reAnd, reOr, reImp, imF, imInclF, imEqF, exAdjLR, exAdjRL, exMono, exImEq, allIntro, allAdjLR, allAdjRL, allMono, frob, bcEx, bcAll, eqRegRe) of
            _ -> okOrL && okOrR && okSliceRT && okRegEpi && okPiIso && okRegAll && okReMono

-- | Verify Sub_(Asm(A)) hyperdoctrine and LCCC Pi_f = Forall_f across MicroHs, {S, K}, and Iota.
testAsmRegSubDoctrine :: Bool
testAsmRegSubDoctrine =
    checkRegSubForCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        && checkRegSubForCA (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        && checkRegSubForCA (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- ---------------------------------------------------------------------------
-- 4. Codiscrete assemblies and equivalence Sub_(Asm(A))(nabla(I)) =~= P_A(I)
-- ---------------------------------------------------------------------------

-- | Exercise Sub_(Asm(A))(nabla(I)) =~= P_A(I) and quantifier equivalences for any PCA.
checkTriposEquivForCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkTriposEquivForCA k s ca =
    let paR = paRefl @a @app @eqv @Nat @(IsZeroPred a) k s ca
        paT = paTrans k s ca paR paR
        subFromPA = paToSubEntails k s ca paT
        paRoundTrip = subToPAEntails k s ca subFromPA
        exEquiv = subCodiscreteExistsEquivPA @a @app @eqv @Nat @Bool @natIsZero @(IsZeroPred a) k s ca
        allEquiv = subCodiscreteForallEquivPA @a @app @eqv @Nat @Bool @natIsZero @(SubTop a Nat) k s ca
        -- Run PA -> Sub -> PA round-trip on Zero
        okRoundTrip = case paRoundTrip of
            MkPAEntails _ h -> case h k (MkSatPred k (caRefl ca k) (MkIsZeroPred Refl)) of
                MkSatPred _ _ (MkIsZeroPred Refl) -> True
        -- Run both directions of Exists_(nabla(f)) =~= PAExists on True via Zero
        okEx = case exEquiv of
            MkSubEquiv (MkSubEntails _ hLR) (MkSubEntails eRL hRL) ->
                let paW :: SatAsmPred a eqv Bool (:~:) (PAExists a eqv Nat Bool (CodiscFunGr Nat Bool natIsZero) (IsZeroPred a)) True k
                    paW = MkSatAsmPred Refl k (caRefl ca k) (MkPAExists (MkCodiscFunGr Refl :: CodiscFunGr Nat Bool natIsZero Zero True) (MkSatPred k (caRefl ca k) (MkIsZeroPred Refl)))
                 in case apply2CA ca eRL k k of
                        Reveal rMid Refl -> case hLR k rMid MkCodiscReal (hRL k k MkCodiscReal paW) of
                            MkSatAsmPred Refl _ _ (MkPAExists (MkCodiscFunGr Refl) (MkSatPred _ _ (MkIsZeroPred Refl))) -> True
        -- Run both directions of Forall_(nabla(f)) =~= PAForall on True
        okAll = case allEquiv of
            MkSubEquiv (MkSubEntails _ hLR) (MkSubEntails eRL hRL) ->
                let paW :: SatAsmPred a eqv Bool (:~:) (PAForall a eqv Nat Bool (CodiscFunGr Nat Bool natIsZero) (SubTop a Nat)) True k
                    paW = MkSatAsmPred Refl k (caRefl ca k) (MkPAForall (\_ -> MkSatPred k (caRefl ca k) MkSubTop))
                 in case apply2CA ca eRL k k of
                        Reveal rMid Refl -> case hLR k rMid MkCodiscReal (hRL k k MkCodiscReal paW) of
                            MkSatAsmPred Refl _ _ (MkPAForall hP) -> case hP (MkCodiscFunGr Refl :: CodiscFunGr Nat Bool natIsZero Zero True) of
                                MkSatPred _ _ MkSubTop -> True
     in okRoundTrip && okEx && okAll

-- | Verify Sub_(Asm(A))(nabla(I)) =~= P_A(I) across MicroHs, {S, K}, and Iota.
testCodiscreteTriposEquiv :: Bool
testCodiscreteTriposEquiv =
    checkTriposEquivForCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        && checkTriposEquivForCA (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        && checkTriposEquivForCA (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | All tests for Asm(A) LCCC and regular-subobject hyperdoctrine.
asmLCCCTests :: [(String, Bool)]
asmLCCCTests =
    [ ("Asm(A) LCCC slices, f*, Sigma_f -| f* -| Pi_f across MicroHs, {S, K}, and Iota", testAsmLCCCAdjoints)
    , ("Asm(A) Sigma and Pi Beck-Chevalley on pullbacks across MicroHs, {S, K}, and Iota", testAsmLCCCBeckChevalley)
    , ("Asm(A) Subobject Heyting hyperdoctrine, regular monos, regular image, and Pi_f =~= Forall_f", testAsmRegSubDoctrine)
    , ("Codiscrete assembly equivalence Sub_(Asm(A))(nabla(I)) =~= P_A(I) across MicroHs, {S, K}, and Iota", testCodiscreteTriposEquiv)
    ]

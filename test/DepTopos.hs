{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime verification tests for Slice 14f: the realizability topos @RT(A)@
over both the combinator term model and the @{S, K}@ combinatory algebra,
finite limits, kernel-pair monomorphism injectivity, subobject classifier
@Omega@, exponentials @Y^X@, power objects @P(X) = Omega^X@, elementary topos
records, and the full faithful finite-limit-preserving embedding
@Asm(A) -> RT(A)@.
-}
module DepTopos (
    toposTests,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Confluence.Dependent (CombConv (..), combConvTrans)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    AsmUnit (..),
    FunGraph (..),
    ProdEq (..),
    ProdReal (..),
    UnitEq (..),
    UnitReal (..),
    compAsmMor,
    funToAsmMor,
    pairComb,
    pairFstLaw,
    pairSndLaw,
    selfAssembly,
 )
import Data.Realizability.Assembly.Nat.Dependent (
    NatRealRel (..),
    natGenAssembly,
    natSuccessor,
    trackedNatToAsmMap,
 )
import Data.Realizability.SystemT.Dependent (numeralC (..))
import Data.Realizability.Topos.Dependent
import Data.Realizability.Topos.Embed.Dependent
import Data.Type.Equality.Dependent (Inspect (..), Matchability, (:~:) (Refl))

-- ---------------------------------------------------------------------------
-- Shared helpers
-- ---------------------------------------------------------------------------

-- | Construct a pair realizer with witnesses for both projections.
mkPairReal ::
    foreach (r1 :: CombTerm) (r2 :: CombTerm) ->
    ( foreach (p :: CombTerm) ->
      CombConv (P1 CApp (CComb CK) p) r1 ->
      CombConv (P2 CApp (CComb CK) (CComb CS) p) r2 ->
      Bool
    ) ->
    Bool
mkPairReal r1 r2 k =
    case pairComb (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra r1 r2 of
        Reveal p Refl ->
            k
                p
                (pairFstLaw (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra r1 r2)
                (pairSndLaw (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra r1 r2)

-- | Build a realizer witness for @n@ in the embedded natural-number assembly.
natEqWit ::
    foreach (n :: Nat) ->
    AsmToRTEq CombTerm Nat (:~:) (NatRealRel (CComb CK) (CComb CJ)) n n (numeralC (CComb CK) (CComb CJ) n)
natEqWit n = MkAsmToRTEq (Reveal n Refl) (Reveal n Refl) Refl (MkNatRealRel CCRefl)

-- | Check a revealed natural number equals @Zero@ at runtime.
isZero :: Nat -> Bool
isZero Zero = True
isZero (Succ _) = False

-- | Check a revealed natural number equals @Succ Zero@ at runtime.
isOne :: Nat -> Bool
isOne (Succ Zero) = True
isOne _ = False

-- | Check a revealed natural number equals @Succ (Succ Zero)@ at runtime.
isTwo :: Nat -> Bool
isTwo (Succ (Succ Zero)) = True
isTwo _ = False

-- ---------------------------------------------------------------------------
-- 1. Category laws and finite limits over CombTerm and {S, K}
-- ---------------------------------------------------------------------------

-- | Verify category laws, terminal object, products, equalizers, and pullbacks in RT(A).
testRTCategoryAndLimits :: Bool
testRTCategoryAndLimits =
    let ca = combTermIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natRT = asmToRTObj (CComb CK) (CComb CS) ca natAsm
        idN = idRT (CComb CK) (CComb CS) ca natRT
        succAsm = funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ)))
        succRT = asmMorToRT (CComb CK) (CComb CS) ca natAsm natAsm succAsm
        twoSucc = compRT (CComb CK) (CComb CS) ca succRT succRT
        -- Category laws
        idL = rtIdLeft (CComb CK) (CComb CS) ca succRT
        idR = rtIdRight (CComb CK) (CComb CS) ca succRT
        ass = rtAssoc (CComb CK) (CComb CS) ca succRT succRT succRT
        cong = rtCompCong (CComb CK) (CComb CS) ca succRT succRT succRT succRT (rtMorEqRefl (CComb CK) (CComb CS) ca succRT) (rtMorEqRefl (CComb CK) (CComb CS) ca succRT)
        -- Terminal object
        bangN = rtBangMor (CComb CK) (CComb CS) ca natRT
        bangUniq = rtBangUnique (CComb CK) (CComb CS) ca bangN
        -- Binary products
        prodNN = rtProdObj (CComb CK) (CComb CS) ca natRT natRT
        fstNN = rtFstMor (CComb CK) (CComb CS) ca natRT natRT
        sndNN = rtSndMor (CComb CK) (CComb CS) ca natRT natRT
        diagMor = rtPairMor (CComb CK) (CComb CS) ca idN idN
        beta1 = rtProdBeta1 (CComb CK) (CComb CS) ca idN idN
        beta2 = rtProdBeta2 (CComb CK) (CComb CS) ca idN idN
        pUniq = rtProdUnique (CComb CK) (CComb CS) ca idN idN diagMor beta1 beta2
        _prodMap = rtProdMapMor (CComb CK) (CComb CS) ca succRT idN
        -- Equalizer of (fst, snd) : Nat x Nat -> Nat (the diagonal subobject)
        _eqDiagObj = rtEqObj (CComb CK) (CComb CS) ca fstNN sndNN
        eqIncl = rtEqInclMor (CComb CK) (CComb CS) ca fstNN sndNN
        eqFk = rtEqForks (CComb CK) (CComb CS) ca fstNN sndNN
        diagForks = rtMorEqTrans (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca diagMor fstNN) (compRT (CComb CK) (CComb CS) ca diagMor sndNN) beta1 (rtMorEqSym beta2)
        eqFac = rtEqFactorMor (CComb CK) (CComb CS) ca fstNN sndNN diagMor diagForks
        eqBt = rtEqBeta (CComb CK) (CComb CS) ca fstNN sndNN diagMor diagForks
        eqUq = rtEqUnique (CComb CK) (CComb CS) ca fstNN sndNN diagMor diagForks eqFac eqBt
        -- Pullback kernel pair Pb(succRT, succRT)
        _kpObj = rtPbObj (CComb CK) (CComb CS) ca succRT succRT
        kp1 = rtPbP1Mor (CComb CK) (CComb CS) ca succRT succRT
        kp2 = rtPbP2Mor (CComb CK) (CComb CS) ca succRT succRT
        kpSq = rtPbSquare (CComb CK) (CComb CS) ca succRT succRT
        kpFac = rtPbFactorMor (CComb CK) (CComb CS) ca succRT succRT idN idN (rtMorEqRefl (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca idN succRT))
        kpBt1 = rtPbBeta1 (CComb CK) (CComb CS) ca succRT succRT idN idN (rtMorEqRefl (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca idN succRT))
        kpBt2 = rtPbBeta2 (CComb CK) (CComb CS) ca succRT succRT idN idN (rtMorEqRefl (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca idN succRT))
        kpUq = rtPbUnique (CComb CK) (CComb CS) ca succRT succRT idN idN (rtMorEqRefl (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca idN succRT)) kpFac kpBt1 kpBt2
        -- Also instantiate on {S, K} combinatory algebra (skIsCombinatoryAlgebra)
        skSelf = selfAssembly skIsCombinatoryAlgebra
        skRT = asmToRTObj (CComb CK) (CComb CS) skIsCombinatoryAlgebra skSelf
        skBangU = rtBangUnique (CComb CK) (CComb CS) skIsCombinatoryAlgebra (rtBangMor (CComb CK) (CComb CS) skIsCombinatoryAlgebra skRT)
        -- Execute concrete realizers at runtime
        r0 = numeralC (CComb CK) (CComb CJ) Zero
        r1 = numeralC (CComb CK) (CComb CJ) (Succ Zero)
        witSucc0 :: AsmMorToRT CombTerm Nat Nat (NatRealRel (CComb CK) (CComb CJ)) (FunGraph Nat Nat (:~:) Succ) Zero (Succ Zero) (numeralC (CComb CK) (CComb CJ) Zero)
        witSucc0 = MkAsmMorToRT (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (MkNatRealRel CCRefl) (MkFunGraph Refl)
        okIdL = case idL of
            MkRTMorEq _ hLR _ _ ->
                mkPairReal
                    r0
                    r1
                    ( \p e1 e2 ->
                        case hLR
                            p
                            ( MkRTComp
                                (MkAsmMorToRT (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (MkNatRealRel e1) (MkFunGraph Refl))
                                (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel e2))
                            ) of
                            MkAsmMorToRT (Reveal n0 Refl) (Reveal n1 Refl) _ (MkFunGraph Refl) -> isZero n0 && isOne n1
                    )
        okIdR = case idR of
            MkRTMorEq _ hLR _ _ ->
                mkPairReal
                    r0
                    r0
                    ( \p e1 e2 ->
                        case hLR
                            p
                            ( MkRTComp
                                (MkAsmToRTEq (Reveal Zero Refl) (Reveal Zero Refl) Refl (MkNatRealRel e1))
                                (MkAsmMorToRT (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (MkNatRealRel e2) (MkFunGraph Refl))
                            ) of
                            MkAsmMorToRT (Reveal n0 Refl) (Reveal n1 Refl) _ (MkFunGraph Refl) -> isZero n0 && isOne n1
                    )
        okBang = case bangUniq of
            MkRTMorEq _ hLR _ _ -> case hLR r0 (MkRTBangRel (natEqWit Zero)) of
                MkRTBangRel (MkAsmToRTEq (Reveal n0 Refl) (Reveal n0' Refl) Refl _) -> isZero n0 && isZero n0'
        okBeta1 = case beta1 of
            MkRTMorEq _ hLR _ _ ->
                mkPairReal
                    r1
                    r1
                    ( \p1 e11 e12 ->
                        mkPairReal
                            r1
                            r1
                            ( \p2 e21 e22 ->
                                mkPairReal
                                    p1
                                    p2
                                    ( \p e1 e2 ->
                                        let pF = CApp p (CComb CK)
                                            pS = CApp p (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                                            dWit =
                                                MkRTPairRel
                                                    (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel (combConvTrans (p1Eq (CComb CK) ca pF p1 e1) e11)))
                                                    (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel (combConvTrans (p2Eq (CComb CK) (CComb CS) ca pF p1 e1) e12)))
                                            fWit =
                                                MkRTFstRel
                                                    (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel (combConvTrans (p1Eq (CComb CK) ca pS p2 e2) e21)))
                                                    (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel (combConvTrans (p2Eq (CComb CK) (CComb CS) ca pS p2 e2) e22)))
                                         in case hLR p (MkRTComp dWit fWit) of
                                                MkAsmToRTEq (Reveal n1 Refl) (Reveal n1' Refl) Refl _ -> isOne n1 && isOne n1'
                                    )
                            )
                    )
        okSK = case skBangU of
            MkRTMorEq _ _ _ _ -> True
     in case (twoSucc, ass, cong, prodNN, pUniq, eqIncl, eqFk, eqUq, kp1, kp2, kpSq, kpUq, witSucc0) of
            _ -> okIdL && okIdR && okBang && okBeta1 && okSK

-- ---------------------------------------------------------------------------
-- 2. Monomorphisms and constructive kernel-pair injectivity
-- ---------------------------------------------------------------------------

-- | Verify rtEqInclIsMono, rtMonoToInj via Pb(m, m), and rtInjToMono on succRT.
testRTMonoAndInjectivity :: Bool
testRTMonoAndInjectivity =
    let ca = combTermIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natRT = asmToRTObj (CComb CK) (CComb CS) ca natAsm
        fstNN = rtFstMor (CComb CK) (CComb CS) ca natRT natRT
        sndNN = rtSndMor (CComb CK) (CComb CS) ca natRT natRT
        incl = rtEqInclMor (CComb CK) (CComb CS) ca fstNN sndNN
        mono = rtEqInclIsMono (CComb CK) (CComb CS) ca fstNN sndNN
        injFromMono = rtMonoToInj (CComb CK) (CComb CS) ca incl mono
        -- Also construct succRT monomorphism directly via rtInjToMono
        succAsm = funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ)))
        succRT = asmMorToRT (CComb CK) (CComb CS) ca natAsm natAsm succAsm
        succInj :: RTTrackedInj CombTerm CApp Nat Nat (AsmToRTEq CombTerm Nat (:~:) (NatRealRel (CComb CK) (CComb CJ))) (AsmMorToRT CombTerm Nat Nat (NatRealRel (CComb CK) (CComb CJ)) (FunGraph Nat Nat (:~:) Succ))
        succInj =
            MkRTTrackedInj
                (CComb CK)
                ( \ra rb (MkAsmMorToRT (Reveal n1 Refl) _ rx1 (MkFunGraph Refl)) (MkAsmMorToRT (Reveal n2 Refl) _ _ (MkFunGraph Refl)) ->
                    MkAsmToRTEq (Reveal n1 Refl) (Reveal n2 Refl) Refl (MkNatRealRel (case rx1 of MkNatRealRel c -> combConvTrans (caK ca @rb ra) c))
                )
        succMono = rtInjToMono (CComb CK) (CComb CS) ca succRT succInj
        succInjBack = rtMonoToInj (CComb CK) (CComb CS) ca succRT succMono
        r1 = numeralC (CComb CK) (CComb CJ) (Succ Zero)
        okSucc = case succInjBack of
            MkRTTrackedInj _ hinj ->
                let w1 = MkAsmMorToRT (Reveal (Succ Zero) Refl) (Reveal (Succ (Succ Zero)) Refl) (MkNatRealRel CCRefl) (MkFunGraph Refl)
                 in case hinj r1 r1 w1 w1 of
                        MkAsmToRTEq (Reveal n1 Refl) (Reveal n1' Refl) Refl _ -> isOne n1 && isOne n1'
        okDiag = case injFromMono of
            MkRTTrackedInj _ hinj ->
                mkPairReal
                    r1
                    r1
                    ( \p e1 e2 ->
                        mkPairReal
                            p
                            p
                            ( \q eq1 eq2 ->
                                mkPairReal
                                    p
                                    q
                                    ( \r er1 er2 ->
                                        let rF = CApp r (CComb CK)
                                            rS = CApp r (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                                            rSF = CApp rS (CComb CK)
                                            rSS = CApp rS (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                                            e11 = combConvTrans (p1Eq (CComb CK) ca rF p er1) e1
                                            e12 = combConvTrans (p2Eq (CComb CK) (CComb CS) ca rF p er1) e2
                                            p1a = combConvTrans (p1Eq (CComb CK) ca rSF p (combConvTrans (p1Eq (CComb CK) ca rS q er2) eq1)) e1
                                            p1b = combConvTrans (p2Eq (CComb CK) (CComb CS) ca rSF p (combConvTrans (p1Eq (CComb CK) ca rS q er2) eq1)) e2
                                            p2a = combConvTrans (p1Eq (CComb CK) ca rSS p (combConvTrans (p2Eq (CComb CK) (CComb CS) ca rS q er2) eq2)) e1
                                            p2b = combConvTrans (p2Eq (CComb CK) (CComb CS) ca rSS p (combConvTrans (p2Eq (CComb CK) (CComb CS) ca rS q er2) eq2)) e2
                                            eqWit =
                                                MkRTEqObjEq
                                                    (MkRTProdEq (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel e11)) (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel e12)))
                                                    (MkRTFstRel (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel p1a)) (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel p1b)))
                                                    (MkRTSndRel (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel p2a)) (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel p2b)))
                                         in case hinj r r eqWit eqWit of
                                                MkRTEqObjEq (MkRTProdEq (MkAsmToRTEq (Reveal n1 Refl) _ Refl _) (MkAsmToRTEq (Reveal n2 Refl) _ Refl _)) _ _ -> isOne n1 && isOne n2
                                    )
                            )
                    )
     in okSucc && okDiag

-- ---------------------------------------------------------------------------
-- 3. Subobject classifier Omega: true, chi_m, pullback, and uniqueness
-- ---------------------------------------------------------------------------

-- | Helper: any morphism into @1@ composed with a domain morphism equals @bang@.
rtMorEqDomBang ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> a -> Type) (y :: Type) (eqY :: y -> y -> a -> Type) (relF :: x -> y -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTMor a app eqv x eqX y eqY relF ->
    RTMorEq a app x RTUnit (RTComp a app k s x y RTUnit relF (RTBangRel a y eqY)) (RTBangRel a x eqX)
rtMorEqDomBang k s ca morF = rtBangUnique k s ca (compRT k s ca morF (rtBangMor k s ca (rtMorCod morF)))

-- | Verify subobject classifier Omega, characteristic square, pullback lift, and rtChiUnique.
testRTSubobjectClassifier :: Bool
testRTSubobjectClassifier =
    let ca = combTermIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natRT = asmToRTObj (CComb CK) (CComb CS) ca natAsm
        idN = idRT (CComb CK) (CComb CS) ca natRT
        fstNN = rtFstMor (CComb CK) (CComb CS) ca natRT natRT
        sndNN = rtSndMor (CComb CK) (CComb CS) ca natRT natRT
        incl = rtEqInclMor (CComb CK) (CComb CS) ca fstNN sndNN
        mono = rtEqInclIsMono (CComb CK) (CComb CS) ca fstNN sndNN
        chiDiag = rtChiMor (CComb CK) (CComb CS) ca incl
        chiSq = rtChiSquare (CComb CK) (CComb CS) ca incl
        -- Pullback test on diagMor = <id, id> : Nat -> Nat x Nat
        diagMor = rtPairMor (CComb CK) (CComb CS) ca idN idN
        beta1 = rtProdBeta1 (CComb CK) (CComb CS) ca idN idN
        beta2 = rtProdBeta2 (CComb CK) (CComb CS) ca idN idN
        diagForks = rtMorEqTrans (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca diagMor fstNN) (compRT (CComb CK) (CComb CS) ca diagMor sndNN) beta1 (rtMorEqSym beta2)
        diagFac = rtEqFactorMor (CComb CK) (CComb CS) ca fstNN sndNN diagMor diagForks
        diagBeta = rtEqBeta (CComb CK) (CComb CS) ca fstNN sndNN diagMor diagForks
        -- chiDiag . diagMor = true . bang_Nat
        bangEq = rtMorEqDomBang (CComb CK) (CComb CS) ca diagFac
        diagSq1 = rtCompCong (CComb CK) (CComb CS) ca diagMor (compRT (CComb CK) (CComb CS) ca diagFac incl) chiDiag chiDiag (rtMorEqSym diagBeta) (rtMorEqRefl (CComb CK) (CComb CS) ca chiDiag)
        diagSq2 = rtAssoc (CComb CK) (CComb CS) ca diagFac incl chiDiag
        diagSq3 = rtCompCong (CComb CK) (CComb CS) ca diagFac diagFac (compRT (CComb CK) (CComb CS) ca incl chiDiag) (compRT (CComb CK) (CComb CS) ca (rtBangMor (CComb CK) (CComb CS) ca (rtMorDom incl)) (rtTrueMor (CComb CK) (CComb CS) ca)) (rtMorEqRefl (CComb CK) (CComb CS) ca diagFac) chiSq
        diagSq4 = rtMorEqSym (rtAssoc (CComb CK) (CComb CS) ca diagFac (rtBangMor (CComb CK) (CComb CS) ca (rtMorDom incl)) (rtTrueMor (CComb CK) (CComb CS) ca))
        diagSq5 = rtCompCong (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca diagFac (rtBangMor (CComb CK) (CComb CS) ca (rtMorDom incl))) (rtBangMor (CComb CK) (CComb CS) ca natRT) (rtTrueMor (CComb CK) (CComb CS) ca) (rtTrueMor (CComb CK) (CComb CS) ca) bangEq (rtMorEqRefl (CComb CK) (CComb CS) ca (rtTrueMor (CComb CK) (CComb CS) ca))
        diagSq =
            rtMorEqTrans
                (CComb CK)
                (CComb CS)
                ca
                (compRT (CComb CK) (CComb CS) ca diagMor chiDiag)
                (compRT (CComb CK) (CComb CS) ca (rtBangMor (CComb CK) (CComb CS) ca natRT) (rtTrueMor (CComb CK) (CComb CS) ca))
                (rtMorEqTrans (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca diagMor chiDiag) (compRT (CComb CK) (CComb CS) ca diagFac (compRT (CComb CK) (CComb CS) ca incl chiDiag)) diagSq1 diagSq2)
                ( rtMorEqTrans
                    (CComb CK)
                    (CComb CS)
                    ca
                    (compRT (CComb CK) (CComb CS) ca diagFac (compRT (CComb CK) (CComb CS) ca incl chiDiag))
                    (compRT (CComb CK) (CComb CS) ca (rtBangMor (CComb CK) (CComb CS) ca natRT) (rtTrueMor (CComb CK) (CComb CS) ca))
                    diagSq3
                    (rtMorEqTrans (CComb CK) (CComb CS) ca (compRT (CComb CK) (CComb CS) ca diagFac (compRT (CComb CK) (CComb CS) ca (rtBangMor (CComb CK) (CComb CS) ca (rtMorDom incl)) (rtTrueMor (CComb CK) (CComb CS) ca))) (compRT (CComb CK) (CComb CS) ca (rtBangMor (CComb CK) (CComb CS) ca natRT) (rtTrueMor (CComb CK) (CComb CS) ca)) diagSq4 diagSq5)
                )
        liftM = rtChiPullback (CComb CK) (CComb CS) ca incl mono diagMor diagSq
        liftBeta = rtChiBeta (CComb CK) (CComb CS) ca incl mono diagMor diagSq
        liftUniq = rtChiLiftUnique (CComb CK) (CComb CS) ca incl mono diagMor diagSq diagFac diagBeta
        -- Uniqueness of chiDiag via rtTestObj / rtTestInclMor / rtTestSquare / rtChiUnique
        tIncl = rtTestInclMor (CComb CK) (CComb CS) ca chiDiag
        tSq = rtTestSquare (CComb CK) (CComb CS) ca chiDiag
        tLift = rtChiPullback (CComb CK) (CComb CS) ca incl mono tIncl tSq
        tBeta = rtChiBeta (CComb CK) (CComb CS) ca incl mono tIncl tSq
        chiUniq = rtChiUnique (CComb CK) (CComb CS) ca incl chiDiag chiSq tLift tBeta
        -- Run concrete realizer through liftM totality (0 -> lifted diagonal element (0, 0))
        r0 = numeralC (CComb CK) (CComb CJ) Zero
        okLift = case liftM of
            MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ hTot ->
                case hTot r0 (natEqWit Zero) of
                    MkSomeRel (MkRTChiLiftRel (MkRTPairRel (MkAsmToRTEq (Reveal n1 Refl) _ Refl _) (MkAsmToRTEq (Reveal n2 Refl) _ Refl _)) (MkRTEqObjEq (MkRTProdEq (MkAsmToRTEq (Reveal n3 Refl) _ Refl _) (MkAsmToRTEq (Reveal n4 Refl) _ Refl _)) _ _)) ->
                        isZero n1 && isZero n2 && isZero n3 && isZero n4
        okChiUniq = case (chiUniq, liftBeta, liftUniq) of
            (MkRTMorEq _ hLR _ _, _, _) ->
                case chiDiag of
                    MkRTMor _ _ _ _ _ _ _ _ _ _ _ rTotC hTotC ->
                        mkPairReal
                            r0
                            r0
                            ( \p e1 e2 ->
                                let pEq = MkRTProdEq (MkAsmToRTEq (Reveal Zero Refl) (Reveal Zero Refl) Refl (MkNatRealRel e1)) (MkAsmToRTEq (Reveal Zero Refl) (Reveal Zero Refl) Refl (MkNatRealRel e2))
                                 in case caApply ca rTotC p of
                                        Reveal rcp Refl ->
                                            case hTotC p pEq of
                                                MkSomeRel rc ->
                                                    case hLR rcp rc of
                                                        MkRTChiRel (MkRTProdEq (MkAsmToRTEq (Reveal n1 Refl) _ Refl _) (MkAsmToRTEq (Reveal n2 Refl) _ Refl _)) _ ->
                                                            isZero n1 && isZero n2
                            )
     in okLift && okChiUniq

-- ---------------------------------------------------------------------------
-- 4. Exponentials Y^X, power objects P(X) = Omega^X, and IsRealizabilityTopos
-- ---------------------------------------------------------------------------

-- | Verify exponentials, currying, beta/eta laws, power objects, and IsRealizabilityTopos.
testRTExponentialsAndTopos :: Bool
testRTExponentialsAndTopos =
    let ca = combTermIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natRT = asmToRTObj (CComb CK) (CComb CS) ca natAsm
        -- Elementary topos witnesses over BOTH CombTerm and {S, K}
        toposComb = realizabilityTopos (CComb CK) (CComb CS) ca
        toposSK = realizabilityTopos (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        -- Exponentials and power objects
        _expNN = rtExpObj (CComb CK) (CComb CS) ca natRT natRT
        _powN = rtPowerObj (CComb CK) (CComb CS) ca natRT
        fstNN = rtFstMor (CComb CK) (CComb CS) ca natRT natRT
        curFst = rtCurryMor (CComb CK) (CComb CS) ca natRT natRT natRT fstNN
        expB = rtExpBeta (CComb CK) (CComb CS) ca natRT natRT natRT fstNN
        expE = rtExpEta (CComb CK) (CComb CS) ca natRT natRT natRT fstNN curFst expB
        -- Execute curFst + rtExpBeta on concrete realizers (2, 1) -> 2
        r2 = numeralC (CComb CK) (CComb CJ) (Succ (Succ Zero))
        r1 = numeralC (CComb CK) (CComb CJ) (Succ Zero)
        okBeta = case (curFst, rtEvalMor (CComb CK) (CComb CS) ca natRT natRT, expB) of
            (MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ hTotCur, _, MkRTMorEq _ hLR _ _) ->
                case hTotCur r2 (natEqWit (Succ (Succ Zero))) of
                    MkSomeRel (MkRTCurryRel _ _) ->
                        mkPairReal
                            r2
                            r1
                            ( \pArg eA1 eA2 ->
                                case (toposComb, toposSK, expE) of
                                    (MkIsRealizabilityTopos _ _ _ _ _ _ _ _ _, MkIsRealizabilityTopos _ _ _ _ _ _ _ _ _, MkRTMorEq _ _ _ _) ->
                                        case compRT (CComb CK) (CComb CS) ca (rtProdMapMor (CComb CK) (CComb CS) ca curFst (idRT (CComb CK) (CComb CS) ca natRT)) (rtEvalMor (CComb CK) (CComb CS) ca natRT natRT) of
                                            MkRTMor _ _ _ _ _ _ _ _ _ _ _ rTotComp hTotComp ->
                                                case caApply ca rTotComp pArg of
                                                    Reveal rcomp Refl ->
                                                        case hTotComp pArg (MkRTProdEq (MkAsmToRTEq (Reveal (Succ (Succ Zero)) Refl) (Reveal (Succ (Succ Zero)) Refl) Refl (MkNatRealRel eA1)) (MkAsmToRTEq (Reveal (Succ Zero) Refl) (Reveal (Succ Zero) Refl) Refl (MkNatRealRel eA2))) of
                                                            MkSomeRel compWit ->
                                                                case hLR rcomp compWit of
                                                                    MkRTFstRel (MkAsmToRTEq (Reveal n2 Refl) _ Refl _) (MkAsmToRTEq (Reveal n1 Refl) _ Refl _) ->
                                                                        isTwo n2 && isOne n1
                            )
     in okBeta

-- ---------------------------------------------------------------------------
-- 5. Full faithful finite-limit-preserving embedding Asm(A) -> RT(A)
-- ---------------------------------------------------------------------------

-- | Verify functoriality, faithfulness, fullness, and terminal/product preservation of Asm(A) -> RT(A).
testRTAssemblyEmbedding :: Bool
testRTAssemblyEmbedding =
    let ca = combTermIsCombinatoryAlgebra
        natAsm = natGenAssembly (CComb CK) (CComb CJ)
        succAsm = funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ)))
        twoAsm = compAsmMor (CComb CK) (CComb CS) ca natAsm succAsm succAsm
        succRT = asmMorToRT (CComb CK) (CComb CS) ca natAsm natAsm succAsm
        twoRT = compRT (CComb CK) (CComb CS) ca succRT succRT
        -- Functoriality
        eqId = asmToRTId (CComb CK) (CComb CS) ca natAsm
        eqComp = asmToRTComp (CComb CK) (CComb CS) ca natAsm natAsm natAsm succAsm succAsm
        -- Faithfulness
        faith = asmToRTFaithful natAsm twoAsm (rtMorEqRefl (CComb CK) (CComb CS) ca (asmMorToRT (CComb CK) (CComb CS) ca natAsm natAsm twoAsm))
        -- Fullness on twoRT = succRT . succRT
        backAsm = rtToAsmMor (CComb CK) (CComb CS) ca natAsm natAsm twoRT
        fullEq = asmToRTFull (CComb CK) (CComb CS) ca natAsm natAsm twoRT
        -- Finite-limit preservation
        termIso = asmToRTTermIso (CComb CK) (CComb CS) ca
        prodIso = asmToRTProdIso (CComb CK) (CComb CS) ca natAsm natAsm
        -- Execute concrete checks
        r0 = numeralC (CComb CK) (CComb CJ) Zero
        r1 = numeralC (CComb CK) (CComb CJ) (Succ Zero)
        okId = case eqId of
            MkRTMorEq _ hLR _ _ ->
                case hLR r0 (MkAsmMorToRT (Reveal Zero Refl) (Reveal Zero Refl) (MkNatRealRel CCRefl) Refl) of
                    MkAsmToRTEq (Reveal n0 Refl) (Reveal n0' Refl) Refl _ -> isZero n0 && isZero n0'
        okComp = case eqComp of
            MkRTMorEq _ hLR _ _ ->
                case hLR r0 (MkAsmMorToRT (Reveal Zero Refl) (Reveal (Succ (Succ Zero)) Refl) (MkNatRealRel CCRefl) (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkFunGraph Refl))) of
                    MkRTComp (MkAsmMorToRT (Reveal n0 Refl) (Reveal n1 Refl) _ (MkFunGraph Refl)) (MkAsmMorToRT _ (Reveal n2 Refl) _ (MkFunGraph Refl)) ->
                        isZero n0 && isOne n1 && isTwo n2
        okFaith = case faith of
            MkAsmMorEq h ->
                case h Zero (Succ (Succ Zero)) (Succ (Succ Zero)) (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkFunGraph Refl)) (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkFunGraph Refl)) of
                    Refl -> True
        okFull = case morTotal backAsm Zero of
            MkExists w (MkRTToAsmRel rBack compW) ->
                case compW of
                    MkRTComp (MkAsmMorToRT _ _ _ (MkFunGraph Refl)) (MkAsmMorToRT _ _ _ (MkFunGraph Refl)) ->
                        case fullEq of
                            MkRTMorEq _ hLR _ _ ->
                                case hLR r0 (MkAsmMorToRT (Reveal Zero Refl) (Reveal w Refl) (MkNatRealRel CCRefl) (MkRTToAsmRel rBack compW)) of
                                    MkRTComp (MkAsmMorToRT _ _ _ (MkFunGraph Refl)) (MkAsmMorToRT _ _ _ (MkFunGraph Refl)) -> isTwo w
        okTerm = case termIso of
            MkRTIso _ _ (MkRTMorEq _ h1 _ _) (MkRTMorEq _ h2 _ _) ->
                case (h1 (CComb CK) (MkRTComp MkTermToRTRel MkRTToTermRel), h2 (CComb CK) (MkRTComp MkRTToTermRel MkTermToRTRel)) of
                    (MkAsmToRTEq (Reveal u1 Refl) (Reveal u2 Refl) MkUnitEq MkUnitReal, MkRTTermEq) ->
                        case (u1, u2) of
                            (MkAsmUnit, MkAsmUnit) -> True
        okProd = case prodIso of
            MkRTIso _ _ (MkRTMorEq _ h1 _ _) (MkRTMorEq _ h2 _ _) ->
                mkPairReal
                    r0
                    r1
                    ( \p e1 e2 ->
                        mkPairReal
                            p
                            p
                            ( \q eq1 eq2 ->
                                let qF = CApp q (CComb CK)
                                    qS = CApp q (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                                    p1a = combConvTrans (p1Eq (CComb CK) ca qF p eq1) e1
                                    p1b = combConvTrans (p2Eq (CComb CK) (CComb CS) ca qF p eq1) e2
                                    p2a = combConvTrans (p1Eq (CComb CK) ca qS p eq2) e1
                                    p2b = combConvTrans (p2Eq (CComb CK) (CComb CS) ca qS p eq2) e2
                                    fWit = MkProdToRTRel (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (Reveal Zero Refl) (Reveal (Succ Zero) Refl) Refl Refl (MkNatRealRel p1a) (MkNatRealRel p1b)
                                    bWit = MkRTToProdRel (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (Reveal Zero Refl) (Reveal (Succ Zero) Refl) Refl Refl (MkNatRealRel p2a) (MkNatRealRel p2b)
                                    bWit1 = MkRTToProdRel (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (Reveal Zero Refl) (Reveal (Succ Zero) Refl) Refl Refl (MkNatRealRel p1a) (MkNatRealRel p1b)
                                    fWit2 = MkProdToRTRel (Reveal Zero Refl) (Reveal (Succ Zero) Refl) (Reveal Zero Refl) (Reveal (Succ Zero) Refl) Refl Refl (MkNatRealRel p2a) (MkNatRealRel p2b)
                                 in case (h1 q (MkRTComp fWit bWit), h2 q (MkRTComp bWit1 fWit2)) of
                                        (MkAsmToRTEq (Reveal ap1 Refl) _ (MkProdEq Refl Refl) (MkProdReal _ _), MkRTProdEq (MkAsmToRTEq (Reveal n0 Refl) _ Refl _) (MkAsmToRTEq (Reveal n1 Refl) _ Refl _)) ->
                                            case ap1 of
                                                MkAsmPair a0 a1 -> isZero a0 && isOne a1 && isZero n0 && isOne n1
                            )
                    )
     in okId && okComp && okFaith && okFull && okTerm && okProd

-- | All Slice 14f realizability topos test cases.
toposTests :: [(String, Bool)]
toposTests =
    [ ("14f RT(A) category laws and finite limits (terminal, products, equalizers, pullbacks) on CombTerm and {S, K}", testRTCategoryAndLimits)
    , ("14f RT(A) monomorphisms and constructive kernel-pair injectivity (rtMonoToInj, rtInjToMono, rtEqInclIsMono)", testRTMonoAndInjectivity)
    , ("14f RT(A) subobject classifier Omega (true, chi_m, pullback lift, rtChiUnique)", testRTSubobjectClassifier)
    , ("14f RT(A) exponentials Y^X, power objects P(X) = Omega^X, beta/eta, and IsRealizabilityTopos", testRTExponentialsAndTopos)
    , ("14f Asm(A) -> RT(A) full faithful finite-limit-preserving embedding (id, comp, faithful, full, term/prod iso)", testRTAssemblyEmbedding)
    ]

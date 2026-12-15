{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime and compile-time tests for Slice 14e: the realizability Category
with Families (CwF) on assemblies ("Data.Realizability.Assembly.CwF.Dependent"),
open System T realizability over @{S, K}@ modest PERs
("DHCore.Dep.Realizability.CwF"), and the interpretation of the Dependent Core
logical fragment, logical substitutions, and Level-1 System F polymorphism
("DHCore.Dep.Realizability.Logical").
-}
module DepLogicalRealizability (logicalRealizabilityTests) where

import DHCore.Dep.Check (Checked (..), checkClosed, wfSig)
import DHCore.Dep.Comb.Realizability (
    CompiledRealizer (..),
    NatReal (..),
    Realizes,
    mhsSysT,
    numeralC (..),
    recMhs (..),
    tToComb (..),
 )
import DHCore.Dep.Hilbert.BetaSyntax (TTy (..))
import DHCore.Dep.Hilbert.SystemTCompile (
    HasTOpen (..),
    ModesForCtx (..),
    RecognizedLogicalSysT (..),
    RecognizedSysTSig (..),
    SysTDeclDesc (..),
    SysTSigOk,
    SysTSigTable,
    SysTTyDesc (..),
    SystemTFragment (..),
    SystemTFragmentCore (..),
    TOpen (..),
    VarMode (..),
    absTO (..),
    absTOTyped,
    checkSysTSig,
    descToTTy (..),
    recognizeClosedSystemT,
    recognizeClosedSystemTExt,
    varModesToTTys (..),
 )
import DHCore.Dep.Logical (
    Level (..),
    LogicalHasType (..),
    LogicalKArgs (..),
    LogicalKind (..),
    LogicalRuntimeType (..),
    LogicalSig,
    LogicalSlotsOk (..),
    checkLogicalSig,
    logicalToHasType,
    mkLogicalWfSig,
    voidSig (..),
    wfVoidSig,
 )
import DHCore.Dep.Logical.NbE (LogicalTypeHit (..))
import DHCore.Dep.Logical.Subst (SubLogTerms (..), SubOk (..))
import DHCore.Dep.Logical.SubstTyping (LogicalTermHit (..))
import DHCore.Dep.Realizability.CwF (
    CtxEl (..),
    CtxElEq (..),
    CtxEnvPER (..),
    NatSKPER (..),
    SubOpen (..),
    TTyPER (..),
    ctxAssembly,
    ctxIsModest,
    interpAbsBeta,
    interpOpenMor,
    interpOpenSec,
    interpSubMor,
    interpSubstLemma,
    interpSubstSecLemma,
    lowerToSKNumeral,
    natSKIsPER,
    realizesNatToTTyPER,
    skNumeralInj,
    substOpenTyped,
    sysTNumeralInj,
    ttyAssembly,
    ttyFam,
    ttyIsModest,
    ttyIsPER,
    ttyNatToRealizes,
 )
import DHCore.Dep.Realizability.Logical (
    ClosedOpenAgreement (..),
    CompiledLogicalSub (..),
    InterpretedLogicalOpen (..),
    LogicalSubFrag (..),
    LogicalSubstResult (..),
    churchBoolInstantiatedAtTTy,
    churchFalseLogical,
    churchFalseRealizesPER,
    churchTrueLogical,
    churchTrueRealizesPER,
    interpLogicalExtOpen,
    interpLogicalOpen,
    interpLogicalSub,
    logicalOpenClosedAgrees,
    logicalOpenToRealizer,
    logicalSubstSoundness,
    polyIdInstantiatedAtTTy,
    polyIdLogical,
    polyIdRealizesPER,
    voidCoreInconsistent,
 )
import DHCore.Dep.Realizability.Syntax (substOpen (..))
import DHCore.Dep.Roles (LeastRoles)
import DHCore.Dep.Sig (Con (..), Decl (..), Is (..), Lookup (..), RoleTable, Sig, Slot (..))
import DHCore.Dep.Subst (HitM (..))
import DHCore.Dep.Syntax (Expr (..), MatchFlag (..), SlotTag (..), TermMode (..), Ty (TCon, TMultMany, TTm))
import DHCore.Dep.Syntax qualified as S
import DHCore.Dep.Typing (Entry (..), HasKind (KCon), LookupEntry (..), WfSig)
import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Lowering.Dependent (skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Morphism.Dependent (CompRel (..), Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Combinator.Confluence.Dependent (CombConv (..))
import Data.Combinator.Dependent (CombOp (..), CombTerm (..), lowerToSK (..))
import Data.Combinator.Elimination.Dependent (lowerToSKBasis)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.CwF.Dependent (
    AsmSec (..),
    AsmSecEq (..),
    ConstFamEq (..),
    ExtEq (..),
    ExtProjGr (..),
    ExtSubGr (..),
    ExtVarGr (..),
    SubFamEq (..),
    constFam,
    constSecToMor,
    extAssembly,
    extBetaP,
    extBetaQ,
    extProjMor,
    extSubMor,
    extUnique,
    extVarSec,
    modAppSec,
    modArrFam,
    modLamSec,
    morToConstSec,
    perFam,
    subFam,
    subSec,
    subSecComp,
    subSecId,
 )
import Data.Realizability.Assembly.Dependent (
    AsmMor (..),
    AsmMorEq (..),
    AsmPair (..),
    Assembly (..),
    FunGraph (..),
    compAsmMor,
    fstAsmMor,
    funToAsmMor,
    idAsmMor,
    prodAssembly,
 )
import Data.Realizability.Assembly.Modest.Dependent (
    InPERDom (..),
    IsModest (..),
    PERDomEq (..),
 )
import Data.Realizability.Assembly.Nat.Dependent (
    natGenAssembly,
    natSuccessor,
    scottNatIsModest,
    trackedNatToAsmMap,
 )
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)
import GHC.Tuple (Tuple2)

natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

-- | Helper to extract the Peano 'Nat' from a 'TTyPER' 'TNat' witness.
readTTyNat :: forall (r1 :: CombTerm) (r2 :: CombTerm). TTyPER TNat r1 r2 -> Int
readTTyNat (MkTTyPER (MkNatSKPER n _ _)) = natToInt n

-- | Helper to build a 'TTyPER' 'TNat' witness for a Peano numeral.
mkSkNumPER ::
    foreach (n :: Nat) ->
    TTyPER TNat (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) (numeralC (CComb CK) (lowerToSK (CComb CJ)) n)
mkSkNumPER n = realizesNatToTTyPER (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) (MkNatReal n CCRefl)

-- | Helper to apply a first-order 'Realizes' witness over @{S, K}@ numerals.
applyRealizer ::
    foreach (ty :: TTy) (c :: CombTerm) ->
    Realizes (CComb CK) (lowerToSK (CComb CJ)) ty c ->
    List Nat ->
    Maybe Int
applyRealizer TNat _ (MkNatReal n _) [] = Just (natToInt n)
applyRealizer TNat _ _ (_ : _) = Nothing
applyRealizer (TArr TNat b) c real (m : ms) =
    applyRealizer
        b
        (CApp c (numeralC (CComb CK) (lowerToSK (CComb CJ)) m))
        (real (numeralC (CComb CK) (lowerToSK (CComb CJ)) m) (MkNatReal m CCRefl))
        ms
applyRealizer (TArr TNat _) _ _ [] = Nothing
applyRealizer (TArr (TArr _ _) _) _ _ _ = Nothing

-- ---------------------------------------------------------------------------
-- 1. CwF structure on assemblies (Data.Realizability.Assembly.CwF.Dependent)
-- ---------------------------------------------------------------------------

-- | Verify CwF families, sections, substitution laws, comprehension beta/eta, and ModExp/PER liftings.
testCwFAssemblyLaws :: Bool
testCwFAssemblyLaws =
    let natAsm = natGenAssembly (CComb CK) (CComb CJ)
        natMod = scottNatIsModest
        sNat = asmSetoid natAsm
        idNat = idAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm
        famNat = constFam natAsm
        _famArr = modArrFam combTermIsCombinatoryAlgebra natAsm natMod
        _famPer = perFam natSKIsPER
        extAsm = extAssembly (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm famNat
        projMor = extProjMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm
        varSec = extVarSec (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra sNat famNat
        prodAsm = prodAssembly (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm natAsm
        fstNatMor = fstAsmMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm
     in case funToAsmMor natAsm (\n -> Reveal (Succ n) Refl) (trackedNatToAsmMap (natSuccessor (CComb CJ))) of
            succMor ->
                let _famSub = subFam sNat succMor famNat
                    secSucc = morToConstSec succMor
                    morBack = constSecToMor secSucc
                    secSub1 = subSec (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra sNat famNat idNat secSucc
                    _secSub2 = subSec (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra sNat famNat succMor secSucc
                    eqId = subSecId sNat famNat secSucc
                    eqComp = subSecComp sNat famNat succMor succMor secSucc
                    subExt = extSubMor (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra sNat natAsm famNat idNat secSub1
                    betaP = extBetaP sNat sNat idNat
                    betaQ = extBetaQ sNat famNat idNat secSub1
                    uniq = extUnique sNat famNat betaP betaQ
                    lamSec = modLamSec (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm natAsm natAsm natMod fstNatMor
                    appSec = modAppSec (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra natAsm natAsm natMod lamSec secSucc
                    okId = case eqId of
                        MkAsmSecEq f -> case f (Succ Zero) (Succ (Succ Zero)) (Succ (Succ Zero)) (MkCompRel (Succ Zero) Refl (MkFunGraph Refl)) (MkFunGraph Refl) of
                            MkConstFamEq Refl -> True
                    okComp = case eqComp of
                        MkAsmSecEq f ->
                            case f
                                Zero
                                (Succ (Succ (Succ Zero)))
                                (Succ (Succ (Succ Zero)))
                                (MkCompRel (Succ (Succ Zero)) (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkFunGraph Refl)) (MkFunGraph Refl))
                                (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkCompRel (Succ (Succ Zero)) (MkFunGraph Refl) (MkFunGraph Refl))) of
                                MkSubFamEq g -> case g (Succ (Succ Zero)) (MkCompRel (Succ Zero) (MkFunGraph Refl) (MkFunGraph Refl)) of
                                    MkConstFamEq Refl -> True
                    okBetaP = case betaP of
                        MkAsmMorEq f ->
                            case f
                                (Succ Zero)
                                (Succ Zero)
                                (Succ Zero)
                                (MkCompRel (MkAsmPair (Succ Zero) (Succ (Succ Zero))) (MkExtSubGr Refl (MkCompRel (Succ Zero) Refl (MkFunGraph Refl))) (MkExtProjGr Refl))
                                Refl of
                                Refl -> True
                    okBetaQ = case betaQ of
                        MkAsmSecEq f ->
                            case f
                                Zero
                                (Succ Zero)
                                (Succ Zero)
                                (MkCompRel (MkAsmPair Zero (Succ Zero)) (MkExtSubGr Refl (MkCompRel Zero Refl (MkFunGraph Refl))) (MkExtVarGr (MkConstFamEq Refl)))
                                (MkCompRel Zero Refl (MkFunGraph Refl)) of
                                MkSubFamEq g -> case g Zero Refl of
                                    MkConstFamEq Refl -> True
                    okUniq = case uniq of
                        MkAsmMorEq f ->
                            case f
                                Zero
                                (MkAsmPair Zero (Succ Zero))
                                (MkAsmPair Zero (Succ Zero))
                                (MkExtSubGr Refl (MkCompRel Zero Refl (MkFunGraph Refl)))
                                (MkExtSubGr Refl (MkCompRel Zero Refl (MkFunGraph Refl))) of
                                MkExtEq Refl (MkConstFamEq Refl) -> True
                    okApp = case secTotal appSec (Succ Zero) of
                        MkExists res _ -> natToInt res == 1
                    okExtra =
                        case asmInhabited extAsm (MkAsmPair Zero Zero) of
                            MkExists _ _ -> case asmInhabited prodAsm (MkAsmPair Zero Zero) of
                                MkExists _ _ -> case morTotal morBack Zero of
                                    MkExists n1 _ -> case morTotal projMor (MkAsmPair n1 Zero) of
                                        MkExists n2 _ -> case secTotal varSec (MkAsmPair Zero n2) of
                                            MkExists n3 _ -> case morTotal subExt n3 of
                                                MkExists (MkAsmPair _ _) _ -> natToInt n3 == 1
                 in okId && okComp && okBetaP && okBetaQ && okUniq && okApp && okExtra

-- ---------------------------------------------------------------------------
-- 2. Modesty of System T numerals & TTyPER over {S, K}
-- ---------------------------------------------------------------------------

-- | Helper for 'testSysTNatModesty' taking the test numeral as a retained parameter.
checkSysTNatModestyAt :: foreach (n :: Nat) -> Bool
checkSysTNatModestyAt n =
    let okMhsInj = case sysTNumeralInj (CComb CK) (CComb CS) (CComb CK) (CComb CJ) recMhs n n mhsSysT CCRefl of
            Refl -> True
        okSkInj = case skNumeralInj n n (caRefl skIsCombinatoryAlgebra (numeralC (CComb CK) (lowerToSK (CComb CJ)) n)) of
            Refl -> True
        okLower = case lowerToSKNumeral n of
            Refl -> True
        okRound = case lowerToSKNumeral n of
            Refl -> case ttyNatToRealizes (lowerToSKBasis (numeralC (CComb CK) (lowerToSK (CComb CJ)) n)) (mkSkNumPER n) of
                MkNatReal k _ -> natToInt k == natToInt n
        okModest = case ttyIsModest TNat of
            MkIsModest m ->
                case asmInhabited (ttyAssembly TNat) (MkExists (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) (MkInPERDom (mkSkNumPER n))) of
                    MkExists r dr ->
                        case m
                            (MkExists (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) (MkInPERDom (mkSkNumPER n)))
                            (MkExists (numeralC (CComb CK) (lowerToSK (CComb CJ)) n) (MkInPERDom (mkSkNumPER n)))
                            r
                            dr
                            dr of
                            MkPERDomEq p -> readTTyNat p == natToInt n
     in okMhsInj && okSkInj && okLower && okRound && okModest

-- | Verify 'sysTNumeralInj', 'skNumeralInj', 'ttyAssembly', 'ttyIsModest', and 'NatReal' bridges.
testSysTNatModesty :: Bool
testSysTNatModesty = checkSysTNatModestyAt (Succ (Succ (Succ Zero)))

-- ---------------------------------------------------------------------------
-- 3. Open System T CwF interpretation, substitution lemma, and absTO beta
-- ---------------------------------------------------------------------------

-- | Helper for 'testOpenSystemTCwFAndSubst' with retained concrete numerals.
checkOpenSystemTCwFAt :: foreach (n2 :: Nat) (n3 :: Nat) -> Bool
checkOpenSystemTCwFAt n2 n3 =
    let dApp :: HasTOpen [TArr TNat TNat, TNat] (TOApp (TOVar Zero) (TOVar (Succ Zero))) TNat
        dApp =
            HTOApp
                (Is TNat)
                (Is TNat)
                (HTOVar (Is (TArr TNat TNat)) LHere)
                (HTOVar (Is TNat) (LThere LHere))
        dSuccBody :: HasTOpen [TNat, TNat] (TOApp TOSucc (TOVar Zero)) TNat
        dSuccBody = HTOApp (Is TNat) (Is TNat) HTOSucc (HTOVar (Is TNat) LHere)
        dLam = absTOTyped (TOApp TOSucc (TOVar Zero)) (Is TNat) dSuccBody
        dArg :: HasTOpen [TNat] (TOApp TOSucc (TOVar Zero)) TNat
        dArg = HTOApp (Is TNat) (Is TNat) HTOSucc (HTOVar (Is TNat) LHere)
        subO = SubOpenCons dLam (SubOpenCons dArg SubOpenNil)
        dSub =
            substOpenTyped
                [TNat]
                [absTO (TOApp TOSucc (TOVar Zero)), TOApp TOSucc (TOVar Zero)]
                [TArr TNat TNat, TNat]
                (TOApp (TOVar Zero) (TOVar (Succ Zero)))
                TNat
                subO
                dApp
        morOpen = interpOpenMor [TArr TNat TNat, TNat] (TOApp (TOVar Zero) (TOVar (Succ Zero))) TNat dApp
        _secOpen = interpOpenSec [TArr TNat TNat, TNat] (TOApp (TOVar Zero) (TOVar (Succ Zero))) TNat dApp
        morSub = interpSubMor [TNat] [absTO (TOApp TOSucc (TOVar Zero)), TOApp TOSucc (TOVar Zero)] [TArr TNat TNat, TNat] subO
        morComp = compAsmMor (CComb CK) (CComb CS) skIsCombinatoryAlgebra (ttyAssembly TNat) morSub morOpen
        morSubst =
            interpOpenMor
                [TNat]
                (substOpen [absTO (TOApp TOSucc (TOVar Zero)), TOApp TOSucc (TOVar Zero)] (TOApp (TOVar Zero) (TOVar (Succ Zero))))
                TNat
                dSub
        subEq =
            interpSubstLemma
                [TNat]
                [absTO (TOApp TOSucc (TOVar Zero)), TOApp TOSucc (TOVar Zero)]
                [TArr TNat TNat, TNat]
                (TOApp (TOVar Zero) (TOVar (Succ Zero)))
                TNat
                dApp
        secEq =
            interpSubstSecLemma
                [TNat]
                [absTO (TOApp TOSucc (TOVar Zero)), TOApp TOSucc (TOVar Zero)]
                [TArr TNat TNat, TNat]
                (TOApp (TOVar Zero) (TOVar (Succ Zero)))
                TNat
                dApp
        el2 :: CtxEl [TNat]
        el2 = MkCtxEl [numeralC (CComb CK) (lowerToSK (CComb CJ)) n2] (CtxEnvCons (mkSkNumPER n2) CtxEnvNil)
        okCtx = case asmInhabited (ctxAssembly [TNat]) el2 of
            MkExists r rr -> case ctxIsModest [TNat] of
                MkIsModest m -> case m el2 el2 r rr rr of
                    MkCtxElEq (CtxEnvCons p _) -> readTTyNat p == natToInt n2
        okSubst = case morTotal morComp el2 of
            MkExists v1 g1 -> case morTotal morSubst el2 of
                MkExists v2 g2 -> case subEq of
                    MkAsmMorEq eqF -> case eqF el2 v1 v2 g1 g2 of
                        MkPERDomEq p -> case secEq of
                            MkAsmSecEq eqS -> case eqS el2 v1 v2 g1 g2 of
                                MkConstFamEq (MkPERDomEq p') ->
                                    readTTyNat p == natToInt n2 + 2 && readTTyNat p' == natToInt n2 + 2
        okBeta =
            readTTyNat
                ( interpAbsBeta
                    [TNat]
                    TNat
                    TNat
                    (TOApp TOSucc (TOVar Zero))
                    [numeralC (CComb CK) (lowerToSK (CComb CJ)) n2]
                    [numeralC (CComb CK) (lowerToSK (CComb CJ)) n2]
                    (numeralC (CComb CK) (lowerToSK (CComb CJ)) n3)
                    (numeralC (CComb CK) (lowerToSK (CComb CJ)) n3)
                    dSuccBody
                    (CtxEnvCons (mkSkNumPER n2) CtxEnvNil)
                    (mkSkNumPER n3)
                )
                == natToInt n3 + 1
        _famUse = ttyFam @Nat @(:~:) TNat
        _perUse = ttyIsPER TNat
     in okCtx && okSubst && okBeta

-- | Verify 'interpOpenMor', 'interpSubMor', 'interpSubstLemma', 'interpSubstSecLemma', and 'interpAbsBeta'.
testOpenSystemTCwFAndSubst :: Bool
testOpenSystemTCwFAndSubst = checkOpenSystemTCwFAt (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))

-- ---------------------------------------------------------------------------
-- 4. Open & closed logical derivations, logical substitutions, and logicalRealizes
-- ---------------------------------------------------------------------------

-- | Signature with one declaration: @data Nat = Z | S Nat@.
natSig :: Sig
natSig = [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]

natTy :: Ty
natTy = TCon Zero

arrTy :: Ty -> Ty -> Ty
arrTy = S.TArr ModeP (TTm (EMatch Unmatchable)) TMultMany S.typeHeadLifted S.typeHeadLifted

zE :: Expr
zE = ECon Zero Zero [] [] [] [] []

sE :: Expr -> Expr
sE x = ECon Zero (Succ Zero) [] [TagTm] [] [] [x]

natE :: Int -> Expr
natE k
    | k <= 0 = zE
    | otherwise = sE (natE (k - 1))

predE :: Expr
predE =
    ELam
        ModeP
        TMultMany
        natTy
        (ECase TMultMany (EVar Zero) natTy [zE, ELam ModeP TMultMany natTy (EVar Zero)])

plusE :: Expr
plusE =
    EFix
        (arrTy natTy (arrTy natTy natTy))
        ( ELam
            ModeP
            TMultMany
            natTy
            ( ECase
                TMultMany
                (EVar Zero)
                (arrTy natTy natTy)
                [ ELam ModeP TMultMany natTy (EVar Zero)
                , ELam
                    ModeP
                    TMultMany
                    natTy
                    (ELam ModeP TMultMany natTy (sE (EApp (EApp (EVar (Succ (Succ (Succ Zero)))) (EVar (Succ Zero))) (EVar Zero))))
                ]
            )
        )

-- | Check Layer-1 closed logical derivation via 'interpLogicalOpen' + 'logicalOpenClosedAgrees' (13c-3).
checkClosedLayer1 :: Expr -> List Nat -> Maybe Int
checkClosedLayer1 e args = case checkClosed natSig e of
    Nothing -> Nothing
    Just (Checked ws ty dh) -> case recognizeClosedSystemT natSig e ty ws dh of
        Nothing -> Nothing
        Just (MkRecognizedLogicalSysT dl frag) ->
            let interp = interpLogicalOpen natSig [] e ty dl frag
                _realizerDirect = logicalOpenToRealizer natSig e ty interp
             in case logicalOpenClosedAgrees natSig e ty interp of
                    MkClosedOpenAgreement _ _ (MkCompiledRealizer _ desc tt _ _ _ _ skReal _) Refl _ ->
                        applyRealizer
                            (descToTTy desc)
                            (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt)
                            skReal
                            args

-- | Check Layer-2 primitive-recursive derivation via 'interpLogicalExtOpen' + 'logicalOpenClosedAgrees'.
checkClosedLayer2 :: Expr -> List Nat -> Maybe Int
checkClosedLayer2 e args = case checkClosed natSig e of
    Nothing -> Nothing
    Just (Checked ws ty dh) -> case recognizeClosedSystemTExt natSig e ty ws dh of
        Nothing -> Nothing
        Just extFrag ->
            let interp = interpLogicalExtOpen natSig [] e ty dh extFrag
             in case logicalOpenClosedAgrees natSig e ty interp of
                    MkClosedOpenAgreement _ _ (MkCompiledRealizer _ desc tt _ _ _ _ skReal _) Refl _ ->
                        applyRealizer
                            (descToTTy desc)
                            (tToComb (CComb CK) (CComb CS) (CComb CK) (lowerToSK (CComb CJ)) (lowerToSK recMhs) tt)
                            skReal
                            args

-- | Helper checking open logical interpretation and substitution on @natSig@ once @tbl@ is refined.
checkNatOpenSub ::
    foreach (rt :: RoleTable) (tbl :: SysTSigTable) ->
    WfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] ->
    LogicalSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] ->
    LeastRoles [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] rt ->
    SysTSigOk [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] rt tbl ->
    Bool
checkNatOpenSub rt (Just SDNat : restTbl) ws ls lr okSig =
    let kNat :: LogicalKind [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] g L0 (TCon Zero) S.KType
        kNat = LKConApp (Is Zero) (Is []) LHere LKArgsNil
        dOpen ::
            LogicalHasType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]
                [ETerm (TCon Zero)]
                L0
                (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero])
                (TCon Zero)
        dOpen =
            LTyCon
                LHere
                (LThere LHere)
                LKArgsNil
                (LSlotsField (KCon LHere) (LTyVar EHere (LLiftedResult kNat)) LSlotsNil)
        coreOpen ::
            SystemTFragmentCore
                False
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]
                rt
                (Just SDNat : restTbl)
                [VMNormal (TDNat Zero)]
                [ETerm (TCon Zero)]
                (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero])
                (TCon Zero)
                (TDNat Zero)
        coreOpen =
            STF_ConNatS
                (Is Zero)
                Refl
                (STF_Var (Is (TDNat Zero)) LHere)
        fragOpen =
            MkSystemTFragment
                rt
                (Just SDNat : restTbl)
                [VMNormal (TDNat Zero)]
                (TDNat Zero)
                (MFCCons MFCNil)
                ws
                ls
                lr
                okSig
                Refl
                coreOpen
        interpOpen =
            interpLogicalOpen
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]
                [ETerm (TCon Zero)]
                (ECon Zero (Succ Zero) [] [TagTm] [] [] [EVar Zero])
                (TCon Zero)
                dOpen
                fragOpen
        d2 ::
            LogicalHasType
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]
                []
                L0
                (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]])
                (TCon Zero)
        d2 =
            LTyCon
                LHere
                (LThere LHere)
                LKArgsNil
                ( LSlotsField
                    (KCon LHere)
                    ( LTyCon
                        LHere
                        (LThere LHere)
                        LKArgsNil
                        (LSlotsField (KCon LHere) (LTyCon LHere LHere LKArgsNil LSlotsNil) LSlotsNil)
                    )
                    LSlotsNil
                )
        core2 ::
            SystemTFragmentCore
                False
                [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]
                rt
                (Just SDNat : restTbl)
                []
                []
                (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]])
                (TCon Zero)
                (TDNat Zero)
        core2 =
            STF_ConNatS
                (Is Zero)
                Refl
                (STF_ConNatS (Is Zero) Refl (STF_ConNatZ (Is Zero) Refl))
        subOk =
            SOCons
                SONil
                ( HitTerm
                    (Is (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]]))
                    (logicalToHasType [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] d2)
                )
                LTHTerm
        subLt = SLTCons SLTNil (LTMTerm d2)
        subFrag =
            LSFConsNormal
                (ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero (Succ Zero) [] [TagTm] [] [] [ECon Zero Zero [] [] [] [] []]])
                (TCon Zero)
                (TDNat Zero)
                core2
                LSFNil
     in case interpLogicalSub [] [VMNormal (TDNat Zero)] subOk subLt subFrag of
            MkCompiledLogicalSub os subO _ -> case interpOpen of
                MkInterpretedLogicalOpen _ modes desc o _ _ hO _ _ _ ->
                    checkOpenSubstAt modes desc os o subO hO
checkNatOpenSub _ _ _ _ _ _ = False

-- | Helper refining @modes ~ [VMNormal (TDNat Zero)]@ and @desc ~ TDNat Zero@ for 'logicalSubstSoundness'.
checkOpenSubstAt ::
    foreach (modes :: List VarMode) (desc :: SysTTyDesc) (os :: List TOpen) (o :: TOpen) ->
    SubOpen [] os [TNat] ->
    HasTOpen (varModesToTTys modes) o (descToTTy desc) ->
    Bool
checkOpenSubstAt [VMNormal (TDNat Zero)] (TDNat Zero) os o subO hO =
    case logicalSubstSoundness [] [VMNormal (TDNat Zero)] os o (TDNat Zero) subO hO of
        MkLogicalSubstResult _ compM subM (MkAsmMorEq eqM) (MkAsmSecEq eqS) ->
            let el0 = MkCtxEl [] CtxEnvNil
             in case morTotal compM el0 of
                    MkExists v1 g1 -> case morTotal subM el0 of
                        MkExists v2 g2 -> case eqM el0 v1 v2 g1 g2 of
                            MkPERDomEq p1 -> case eqS el0 v1 v2 g1 g2 of
                                MkConstFamEq (MkPERDomEq p2) ->
                                    readTTyNat p1 == 3 && readTTyNat p2 == 3
checkOpenSubstAt _ _ _ _ _ _ = False

-- | Verify open Layer-1 derivation in @[ETerm Nat]@, logical substitution 'SubOk'/'SubLogTerms', and closed 'logicalRealizes'.
testLogicalOpenAndClosedRealizes :: Bool
testLogicalOpenAndClosedRealizes =
    let okClosed1 =
            checkClosedLayer1 (ELam ModeP TMultMany natTy (sE (EVar Zero))) [Succ (Succ Zero)] == Just 3
                && checkClosedLayer1 (EApp predE (natE 3)) [] == Just 2
        okClosed2 =
            checkClosedLayer2 (EApp (EApp plusE (natE 2)) (natE 3)) [] == Just 5
        okOpenSub = case wfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] of
            Nothing -> False
            Just ws0 -> case checkLogicalSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] of
                Nothing -> False
                Just ls0 ->
                    case checkSysTSig
                        [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]]
                        (mkLogicalWfSig [MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon Zero)]]] ws0 ls0) of
                        MkRecognizedSysTSig rt tbl ws ls lr okSig -> checkNatOpenSub rt tbl ws ls lr okSig
     in okClosed1 && okClosed2 && okOpenSub

-- ---------------------------------------------------------------------------
-- 5. Realizability consistency for empty Void enumeration
-- ---------------------------------------------------------------------------

-- | Compile-time proof witness that no closed System T core derivation inhabits @Void@.
noVoidInhabitant ::
    foreach (rt :: RoleTable) (tbl :: SysTSigTable) (e :: Expr) ->
    SystemTFragmentCore allowFix [MkDecl [] []] rt tbl [] [] e (TCon Zero) (TDEnum Zero Zero []) ->
    Void
noVoidInhabitant rt tbl e core =
    voidCoreInconsistent voidSig rt tbl e (TCon Zero) Zero core

-- | Verify consistency witness and check that @Void@ is classified as an empty enumeration.
testLogicalVoidConsistency :: Bool
testLogicalVoidConsistency =
    let _witness ::
            foreach (rt :: RoleTable) (tbl :: SysTSigTable) (e :: Expr) ->
            SystemTFragmentCore False [MkDecl [] []] rt tbl [] [] e (TCon Zero) (TDEnum Zero Zero []) ->
            Void
        _witness = noVoidInhabitant
     in case checkLogicalSig voidSig of
            Nothing -> False
            Just ls -> case checkSysTSig voidSig (mkLogicalWfSig voidSig wfVoidSig ls) of
                MkRecognizedSysTSig _ tbl _ _ _ _ -> case tbl of
                    d0 : rest -> case rest of
                        [] -> case d0 of
                            Just (SDEnum Zero []) -> True
                            _ -> False
                        _ : _ -> False
                    [] -> False

-- ---------------------------------------------------------------------------
-- 6. Level-1 System F polymorphism via IntersectPER over {S, K}
-- ---------------------------------------------------------------------------

-- | Helper for 'testSystemFL1IntersectPER' taking retained concrete numerals.
checkSystemFL1At :: foreach (n2 :: Nat) (n5 :: Nat) (n7 :: Nat) -> Bool
checkSystemFL1At n2 n5 n7 =
    let _dId = polyIdLogical @[] @[]
        _dTrue = churchTrueLogical @[] @[]
        _dFalse = churchFalseLogical @[] @[]
        _pId = polyIdRealizesPER
        _pTrue = churchTrueRealizesPER
        _pFalse = churchFalseRealizesPER
        okId = case polyIdInstantiatedAtTTy TNat of
            MkTTyPER f -> case mkSkNumPER n5 of
                MkTTyPER b5 ->
                    readTTyNat
                        ( MkTTyPER
                            ( f
                                (numeralC (CComb CK) (lowerToSK (CComb CJ)) n5)
                                (numeralC (CComb CK) (lowerToSK (CComb CJ)) n5)
                                b5
                            )
                        )
                        == natToInt n5
        okTrue = case churchBoolInstantiatedAtTTy TNat (CComb CK) churchTrueRealizesPER of
            MkTTyPER f -> case mkSkNumPER n2 of
                MkTTyPER b2 -> case mkSkNumPER n7 of
                    MkTTyPER b7 ->
                        readTTyNat
                            ( MkTTyPER
                                ( f
                                    (numeralC (CComb CK) (lowerToSK (CComb CJ)) n2)
                                    (numeralC (CComb CK) (lowerToSK (CComb CJ)) n2)
                                    b2
                                    (numeralC (CComb CK) (lowerToSK (CComb CJ)) n7)
                                    (numeralC (CComb CK) (lowerToSK (CComb CJ)) n7)
                                    b7
                                )
                            )
                            == natToInt n2
        okFalse =
            case churchBoolInstantiatedAtTTy
                TNat
                (CApp (CComb CK) (CApp (CApp (CComb CS) (CComb CK)) (CComb CK)))
                churchFalseRealizesPER of
                MkTTyPER f -> case mkSkNumPER n2 of
                    MkTTyPER b2 -> case mkSkNumPER n7 of
                        MkTTyPER b7 ->
                            readTTyNat
                                ( MkTTyPER
                                    ( f
                                        (numeralC (CComb CK) (lowerToSK (CComb CJ)) n2)
                                        (numeralC (CComb CK) (lowerToSK (CComb CJ)) n2)
                                        b2
                                        (numeralC (CComb CK) (lowerToSK (CComb CJ)) n7)
                                        (numeralC (CComb CK) (lowerToSK (CComb CJ)) n7)
                                        b7
                                    )
                                )
                                == natToInt n7
     in okId && okTrue && okFalse

-- | Verify 'polyIdLogical', 'churchTrueLogical', 'churchFalseLogical' in 'IntersectPER' instantiated at 'TNat'.
testSystemFL1IntersectPER :: Bool
testSystemFL1IntersectPER =
    checkSystemFL1At
        (Succ (Succ Zero))
        (Succ (Succ (Succ (Succ (Succ Zero)))))
        (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))

-- | All Slice 14e logical realizability and assembly CwF tests.
logicalRealizabilityTests :: List (Tuple2 String Bool)
logicalRealizabilityTests =
    [ ("14e assembly CwF: families, sections, substitution laws, comprehension beta/eta, and ModExp/PER liftings", testCwFAssemblyLaws)
    , ("14e System T Nat modesty: numeral injectivity on mhsSysT/skSysT and TTyPER TNat round trip", testSysTNatModesty)
    , ("14e open System T CwF: interpOpenMor, interpSubMor, interpSubstLemma, and absTO beta (2 -> 4)", testOpenSystemTCwFAndSubst)
    , ("14e logical fragment: open SubOk/SubLogTerms substitution, Layer-1/2 closed agreement with logicalRealizes", testLogicalOpenAndClosedRealizes)
    , ("14e realizability consistency: uninhabited Void enumeration", testLogicalVoidConsistency)
    , ("14e Level-1 System F IntersectPER: polymorphic id (5 -> 5) and Church booleans instantiated at TNat", testSystemFL1IntersectPER)
    ]

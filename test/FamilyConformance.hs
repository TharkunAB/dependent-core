{-# LANGUAGE DependentTypes #-}

-- | Force checked family declarations, signature-indexed instances and rejection controls.
module FamilyConformance (checkFamilyKernel) where

import Control.Monad (unless)
import DHCore.Dep.Check
import DHCore.Dep.Erase (eraseTy)
import DHCore.Dep.EraseThm (eraseTerm)
import DHCore.Dep.Family.Equation
import DHCore.Dep.Family.Pattern
import DHCore.Dep.Family.Redex (developAt)
import DHCore.Dep.Family.RegistryToken (RegistryToken (..), linkRegistryToken, linkedParameters)
import DHCore.Dep.Family.Select (findBranch)
import DHCore.Dep.Force (coSize, derivSize, wfSigSize)
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Sig
import DHCore.Dep.Step (CastRValue (..), Value (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Entry (ERet, EType))
import DHCore.Dep.Untyped (U (..))
import Data.Maybe (isNothing)

checkFamilyKernel :: IO ()
checkFamilyKernel = do
    let bool = TCon 0
        other = TCon 1
        family = 2
        args = [kType]
        first = MkFamilyRule [] [Constructor 0 []] bool
        later = MkFamilyRule args [Capture] (TVar 0)
        dataDecl = MkDecl [] [MkCon []]
        sig = [dataDecl, dataDecl, MkFamilyDecl args ClosedEquations [first, later]]
        good = CoFamily family 0 [] [bool]
        fallback = CoFamily family 1 [other] [other]
        yes msg co l r = case coSynth sig NoRoles [] co of
            Just (CoSynth a b pf) | a == l && b == r && coSize pf > 0 -> pure ()
            _ -> fail msg
        no msg co = unless (isNothing (coSynth sig NoRoles [] co)) (fail msg)
    case wfSig sig of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "well-formed closed family rejected"
    yes "first axiom" good (TFam family [bool]) bool
    yes "later axiom" fallback (TFam family [other]) other
    yes "nominal congruence" (CoFamilyCong family [CoRefl bool]) (TFam family [bool]) (TFam family [bool])
    no "accepted forged LHS" (CoFamily family 0 [] [other])
    no "accepted earlier incompatible branch" (CoFamily family 1 [bool] [bool])
    no "accepted invalid branch index" (CoFamily family 2 [] [bool])
    no "accepted wrong argument count" (CoFamily family 1 [] [other])
    no "accepted family-based apartness" (CoFamily family 1 [TFam family [bool]] [TFam family [bool]])
    unless (isNothing (checkKind sig NoRoles [] (TCon family) kType)) (fail "family accepted as rigid constructor")
    unless (isNothing (wfSig [dataDecl, MkFamilyDecl args OpenEquations [first, later]])) (fail "overlapping open rules accepted")
    unless (isNothing (wfSig [dataDecl, MkFamilyDecl args ClosedEquations [MkFamilyRule [] [Capture] bool]])) (fail "wrong family capture count accepted")
    let withNew = sig ++ [MkNewDecl [] bool]
        forgedRole = RCoCon family [RARep (RCoNew 3 [])]
    unless (isNothing (checkRCoClosed withNew forgedRole)) (fail "family argument accepted representational newtype evidence")
    let con = ECon 0 0 [] [] [] [] []
        cast = ECast con (CoSym good)
    case checkClosed sig cast of
        Just (Checked ws t pf) | t == TFam family [bool] && derivSize pf > 0 -> case eval sig ws 2 cast pf of
            Evaluated v _ (VCastR (CRVCast _ _ _)) final | derivSize final > 0 && eraseTerm v == eraseTerm con && eraseTerm cast == eraseTerm con -> pure ()
            _ -> fail "family cast did not reach the erased constructor value"
        _ -> fail "family-headed constructor cast rejected"
    putStrLn "PASS checked family declarations, 3 nominal coercions, 9 rejection controls and constructor cast"

    checkFamilyCaptureOrder
    checkPromotedFamilyPatterns
    checkRegisteredNeutralFamily
    checkIdxFamily
    checkParamPatAndRepeatFamily
    checkPromotedGadtFamily

-- | Scope capture kinds in source order and check the exact axiom substitution.
checkFamilyCaptureOrder :: IO ()
checkFamilyCaptureOrder = do
    let bool = TCon 0
        char = TCon 1
        dataDecl = MkDecl [] [MkCon []]
        captures = [Capture, Capture]
        kindArgs = [kType, kVal (TVar 0)]
        dependent = MkFamilyDecl kindArgs OpenEquations [MkFamilyRule kindArgs captures TMatchability]
        escaped = MkFamilyDecl kindArgs OpenEquations [MkFamilyRule (reverse kindArgs) captures TMatchability]
        firstArgs = [kType, kType]
        first = MkFamilyDecl firstArgs ClosedEquations [MkFamilyRule firstArgs captures (TVar 1)]
        signature = [dataDecl, dataDecl, dependent, first]
        actual = [TMatchability, TTm (EMatch Matchable)]
        firstUse = CoFamily 3 0 [bool, char] [bool, char]
        forged = CoFamily 3 0 [char, bool] [bool, char]
        yes msg co l r = case coSynth signature NoRoles [] co of
            Just (CoSynth a b pf) | a == l && b == r && coSize pf > 0 -> pure ()
            _ -> fail msg
    case wfSig signature of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "well-scoped dependent captures rejected"
    yes "dependent captures did not instantiate" (CoFamily 2 0 actual actual) (TFam 2 actual) TMatchability
    yes "First Bool Char did not reduce to Bool" firstUse (TFam 3 [bool, char]) bool
    unless (isNothing (wfSig [dataDecl, dataDecl, escaped, first])) (fail "capture kind escaped its telescope")
    unless (isNothing (coSynth signature NoRoles [] (CoTrans (CoSym firstUse) forged))) (fail "old-order captures forged Bool ~ Char")
    putStrLn "PASS dependent family captures and First projection, rejected scope escape and forged permutation"

-- | Check a closed Holds-shaped family and nominal promoted-pattern exclusions.
checkPromotedFamilyPatterns :: IO ()
checkPromotedFamilyPatterns = do
    let bit = TCon 0
        form = TCon 1
        unit = TCon 2
        void = TCon 3
        pair a b = tConApp 4 [a, b]
        either a b = tConApp 5 [a, b]
        ctor d tag = TPro d tag []
        yesBit = ctor 0 0 []
        noBit = ctor 0 1 []
        yesForm = ctor 1 0 [yesBit]
        noForm = ctor 1 0 [noBit]
        flag = unmatchableTy
        holds m x = TFam 7 [m, x]
        formSlot = SField TMultMany form
        pairDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar 1), SField TMultMany (TVar 1)]]
        eitherDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar 1)], MkCon [SField TMultMany (TVar 0)]]
        decls =
            [ MkDecl [] [MkCon [], MkCon []]
            , MkDecl [] [MkCon [SField TMultMany bit], MkCon [formSlot, formSlot], MkCon [formSlot, formSlot], MkCon [formSlot, formSlot]]
            , MkDecl [] [MkCon []]
            , MkDecl [] []
            , pairDecl
            , eitherDecl
            , MkDecl [kType] [MkCon []]
            ]
        matchKind = kVal TMatchability
        formKind = kVal form
        args = [matchKind, formKind]
        branch pat rhs = MkFamilyRule [matchKind] [Capture, pat] rhs
        branch2 tag rhs = MkFamilyRule [matchKind, formKind, formKind] [Capture, Promoted 1 tag [] [Capture, Capture]] rhs
        yesPattern = Promoted 1 0 [] [Promoted 0 0 [] []]
        noPattern = Promoted 1 0 [] [Promoted 0 1 [] []]
        first = branch yesPattern unit
        second = branch noPattern void
        both = branch2 1 (pair (holds flag (TVar 1)) (holds flag (TVar 0)))
        one = branch2 2 (either (holds flag (TVar 1)) (holds flag (TVar 0)))
        implies = branch2 3 (tArrLifted ModeP (TVar 2) TMultMany (holds (TVar 2) (TVar 1)) (holds (TVar 2) (TVar 0)))
        rules = [first, second, both, one, implies]
        sig = decls ++ [MkFamilyDecl args ClosedEquations rules]
        openSig = decls ++ [MkFamilyDecl args OpenEquations rules]
        fallback = MkFamilyRule args [Capture, Capture] void
        prioritySig = decls ++ [MkFamilyDecl args ClosedEquations [first, fallback]]
        witness s g msg co l r = case coSynth s NoRoles g co of
            Just (CoSynth a b pf) | a == l && b == r && coSize pf > 0 -> pure ()
            _ -> fail msg
        reject s g msg co = unless (isNothing (coSynth s NoRoles g co)) (fail msg)
        wf s msg = case wfSig s of
            Just proof | wfSigSize proof > 0 -> pure ()
            _ -> fail msg
        noWf s msg = unless (isNothing (wfSig s)) (fail msg)
        binary k = ctor 1 k [yesForm, noForm]
        argsOf x = [flag, x]
        rightOf x = holds flag x
    wf sig "the closed promoted registry did not kind-check"
    wf openSig "the disjoint promoted registry did not kind-check"
    wf prioritySig "the promoted priority registry did not kind-check"
    witness sig [] "nested True branch" (CoFamily 7 0 [flag] (argsOf yesForm)) (rightOf yesForm) unit
    witness sig [] "nested False branch" (CoFamily 7 1 [flag] (argsOf noForm)) (rightOf noForm) void
    witness sig [] "BAnd captures" (CoFamily 7 2 [flag, yesForm, noForm] (argsOf (binary 1))) (rightOf (binary 1)) (pair (rightOf yesForm) (rightOf noForm))
    witness sig [] "BOr captures" (CoFamily 7 3 [flag, yesForm, noForm] (argsOf (binary 2))) (rightOf (binary 2)) (either (rightOf yesForm) (rightOf noForm))
    witness sig [] "BImp captures" (CoFamily 7 4 [flag, yesForm, noForm] (argsOf (binary 3))) (rightOf (binary 3)) (tArrLifted ModeP flag TMultMany (rightOf yesForm) (rightOf noForm))
    witness openSig [] "disjoint open promoted equation" (CoFamily 7 1 [flag] (argsOf noForm)) (rightOf noForm) void
    witness prioritySig [] "known nested mismatch enables fallback" (CoFamily 7 1 (argsOf noForm) (argsOf noForm)) (rightOf noForm) void
    let unknown = ctor 1 0 [TVar 0]
    reject prioritySig [EType (kVal bit)] "unknown earlier branch enabled fallback" (CoFamily 7 1 (argsOf unknown) (argsOf unknown))
    reject prioritySig [] "matching earlier branch enabled fallback" (CoFamily 7 1 (argsOf yesForm) (argsOf yesForm))
    reject sig [] "wrong promoted constructor tag selected" (CoFamily 7 0 [flag] (argsOf noForm))
    reject sig [] "wrong promoted declaration selected" (CoFamily 7 0 [flag] (argsOf (ctor 0 0 [])))
    reject sig [] "wrong promoted constructor arity accepted" (CoFamily 7 0 [flag] (argsOf (ctor 1 0 [])))
    reject sig [] "captures were accepted in reverse order" (CoFamily 7 2 [flag, noForm, yesForm] (argsOf (binary 1)))
    noWf (decls ++ [MkFamilyDecl args OpenEquations [first, first]]) "overlapping promoted equations accepted"
    noWf (decls ++ [MkFamilyDecl [kVal (tConApp 6 [bit])] ClosedEquations [MkFamilyRule [] [Promoted 6 0 [] []] unit]]) "parameterized promotion accepted without parameters"
    let rawArgs = [eraseTy flag, eraseTy (ctor 2 0 [])]
    unless (isNothing (findBranch [first] rawArgs)) (fail "same constructor tag matched a different declaration")
    case findBranch [first, fallback] rawArgs of
        Just _ -> pure ()
        Nothing -> fail "a different known declaration supplied no rigid mismatch"
    unless (isNothing (findBranch [first, fallback] [eraseTy flag, UCon 2 0 [UVar 0]])) (fail "unknown nested field supplied a mismatch")
    unless (isNothing (findBranch [first, fallback] [eraseTy flag, UNode 0 1 []])) (fail "a type constructor spine supplied a promoted mismatch")
    let knownFalse = map eraseTy (argsOf noForm)
        earlierUnknown = map eraseTy (argsOf unknown)
    unless (developAt prioritySig 7 earlierUnknown knownFalse == UFam 7 knownFalse) (fail "development used a branch that was unknown before its arguments developed")
    unless (developAt prioritySig 7 knownFalse knownFalse == eraseTy void) (fail "development did not contract the known promoted fallback")
    putStrLn "PASS promoted family patterns, nested priority, declaration identity, and capture order"

-- | Check RegisteredNeutral family formation, congruence, newtype wrapping, and non-reduction controls.
checkRegisteredNeutralFamily :: IO ()
checkRegisteredNeutralFamily = do
    let unitDecl = MkDecl [] [MkCon []]
        unit = TCon 0
        unitVal = TPro 0 0 [] []
        params = [kType, kVal (TVar 0)]
        rawToken = RegistryToken [1, 2, 3] params
        otherCode = RegistryToken [1, 2, 4] params
        otherHeader = RegistryToken [1, 2, 3] [kType]
    unless (isNothing (linkRegistryToken (RegistryToken [] params) (RegistryToken [] params))) $
        fail "empty registry token accepted"
    unless (isNothing (linkRegistryToken rawToken otherCode)) $
        fail "mismatched registry code accepted"
    unless (isNothing (linkRegistryToken rawToken otherHeader)) $
        fail "mismatched registry header accepted"
    token <- maybe (fail "valid registry token rejected") pure (linkRegistryToken rawToken rawToken)
    unless (linkedParameters token == params) $
        fail "linkedParameters disagrees with token header"
    unless (not (consistentRules (RegisteredNeutral token) [])) $
        fail "consistentRules accepted RegisteredNeutral"
    let famDecl = MkFamilyDecl params (RegisteredNeutral token) []
        newDecl = MkNewDecl params (TFam 1 [TVar 1, TVar 0])
        sig = [unitDecl, famDecl, newDecl]
        dummyRule = MkFamilyRule params [Capture, Capture] unit
    case wfSig sig of
        Just pf | wfSigSize pf > 0 -> pure ()
        _ -> fail "well-formed RegisteredNeutral family and newtype rejected"
    unless (isNothing (wfSig [unitDecl, MkFamilyDecl params (RegisteredNeutral token) [dummyRule]])) $
        fail "RegisteredNeutral with executable rules accepted by wfSig"
    unless (isNothing (wfSig [unitDecl, MkFamilyDecl [kType] (RegisteredNeutral token) []])) $
        fail "RegisteredNeutral with mismatched parameter header accepted by wfSig"
    case checkKind sig NoRoles [] (TFam 1 [unit, unitVal]) kType of
        Just _ -> pure ()
        Nothing -> fail "KFamily failed on RegisteredNeutral"
    case coSynth sig NoRoles [] (CoFamilyCong 1 [CoRefl unit, CoRefl unitVal]) of
        Just (CoSynth l r pf) | l == TFam 1 [unit, unitVal] && r == TFam 1 [unit, unitVal] && coSize pf > 0 -> pure ()
        _ -> fail "CFamilyCong failed on RegisteredNeutral"
    case checkRCoClosed sig (RCoNew 2 [unit, unitVal]) of
        Just _ -> pure ()
        Nothing -> fail "RCNew over RegisteredNeutral newtype failed"
    unless (isNothing (coSynth sig NoRoles [] (CoFamily 1 0 [unit, unitVal] [unit, unitVal]))) $
        fail "CFamily reduced a RegisteredNeutral family"
    unless (isNothing (checkKind sig NoRoles [] (TCon 1) kType)) $
        fail "RegisteredNeutral accepted as rigid constructor"
    unless (isNothing (checkRCoClosed sig (RCoCon 1 [RANom (CoRefl unit), RANom (CoRefl unitVal)]))) $
        fail "RegisteredNeutral accepted representational constructor congruence"
    let erasedArgs = [eraseTy unit, eraseTy unitVal]
    unless (developAt [unitDecl, MkFamilyDecl params (RegisteredNeutral token) [dummyRule]] 1 erasedArgs erasedArgs == UFam 1 erasedArgs) $
        fail "developAt reduced a RegisteredNeutral family"
    putStrLn "PASS RegisteredNeutral kernel formation, congruence, newtype wrapping, and 9 rejection controls"

-- | Check index-valued type families ('MkIdxFamilyDecl'), irrelevant-mode 'ETy', and rejection controls.
checkIdxFamily :: IO ()
checkIdxFamily = do
    let kF = KFun (TTm (EMatch Matchable)) kType kType
        -- 0: newtype IdentityT (m :: Type -> Type) (a :: Type) = MkIdentityT (m a)
        identityTDecl = MkNewDecl [kF, kType] (TApp (TVar 1) (TVar 0))
        -- 1: type family MonadSpec (m :: Type -> Type) (a :: Type) :: Type
        --    MonadSpec (IdentityT m) a = IdentityTSpec m a
        monadSpecDecl =
            MkFamilyDecl
                [kF, kType]
                OpenEquations
                [MkFamilyRule [kF, kType] [Constructor 0 [Capture], Capture] (tConApp 2 [TVar 1, TVar 0])]
        -- 2: data IdentityTSpec (m :: Type -> Type) (a :: Type) = MkIdentityTSpec (MonadSpec m a)
        identityTSpecDecl =
            MkDecl [kF, kType] [MkCon [SField TMultMany (TFam 1 [TVar 1, TVar 0])]]
        -- 3: type family PureOp (m :: Type -> Type) (a :: Type) (x :: a) :: MonadSpec m a
        --    PureOp (IdentityT m) a x = MkIdentityTSpec (PureOp m a x) |> sym (MonadSpec (IdentityT m) a)
        pureOpParams = [kF, kType, kVal (TVar 0)]
        pureOpRes = TFam 1 [TVar 2, TVar 1]
        pureOpRhs =
            TTm
                ( ECast
                    (ECon 2 0 [TVar 2, TVar 1] [TagTm] [] [] [ETy (TFam 3 [TVar 2, TVar 1, TVar 0])])
                    (CoSym (CoFamily 1 0 [TVar 2, TVar 1] [tConApp 0 [TVar 2], TVar 1]))
                )
        pureOpRule = MkFamilyRule pureOpParams [Constructor 0 [Capture], Capture, Capture] pureOpRhs
        pureOpDecl = MkIdxFamilyDecl pureOpParams pureOpRes OpenEquations [pureOpRule]
        -- 4: data IdentityTWitness (m :: Type -> Type) (a :: Type) (mx :: IdentityTSpec m a) where
        --      IdentityTW :: forall (inner :: MonadSpec m a). (mx ~ MkIdentityTSpec inner) => MonadWitness m a inner -> IdentityTWitness m a mx
        identityTWitDecl =
            MkDecl
                [kF, kType, kVal (tConApp 2 [TVar 1, TVar 0])]
                [ MkCon
                    [ SEx (kVal (TFam 1 [TVar 2, TVar 1]))
                    , SEq (kVal (tConApp 2 [TVar 3, TVar 2])) (kVal (tConApp 2 [TVar 3, TVar 2])) (MkEqn (TVar 1) (TPro 2 0 [TVar 3, TVar 2] [TVar 0]))
                    , SField TMultMany (TFam 5 [TVar 4, TVar 3, TVar 1])
                    ]
                ]
        -- 5: type family MonadWitness (m :: Type -> Type) (a :: Type) (mx :: MonadSpec m a) :: Type
        monadWitDecl = MkFamilyDecl [kF, kType, kVal (TFam 1 [TVar 1, TVar 0])] OpenEquations []
        -- 6: data LawfulMonad (m :: Type -> Type) = C:LawfulMonad (forall a. foreach (x :: a) -> MonadWitness m a (PureOp m a x))
        mPureWMethodTy =
            TAll
                ModeP
                unmatchableTy
                kType
                (TPi ModeP Required TMultMany (TVar 0) (TFam 5 [TVar 2, TVar 1, TFam 3 [TVar 2, TVar 1, TVar 0]]))
        lawfulMonadDecl = MkDecl [kF] [MkCon [SField TMultMany mPureWMethodTy]]
        sig = [identityTDecl, monadSpecDecl, identityTSpecDecl, pureOpDecl, identityTWitDecl, monadWitDecl, lawfulMonadDecl]
        ctx = [EType (kVal (TVar 0)), EType kType, EType kF]
        mVar = TVar 2
        aVar = TVar 1
        xVar = TVar 0
    -- 1. Self-recursive MkIdxFamilyDecl signature validation.
    case wfSig sig of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "well-formed self-recursive MkIdxFamilyDecl signature rejected"
    -- 2. KIdxFamily kinding in open context.
    case checkKind sig NoRoles ctx (TFam 3 [mVar, aVar, xVar]) (kVal (TFam 1 [mVar, aVar])) of
        Just _ -> pure ()
        Nothing -> fail "KIdxFamily failed on PureOp m a x"
    -- 3. CFamilyIdx reduction axiom and CFamilyIdxCong congruence.
    let expectedRhs =
            TTm
                ( ECast
                    (ECon 2 0 [mVar, aVar] [TagTm] [] [] [ETy (TFam 3 [mVar, aVar, xVar])])
                    (CoSym (CoFamily 1 0 [mVar, aVar] [tConApp 0 [mVar], aVar]))
                )
    case coSynth sig NoRoles ctx (CoFamily 3 0 [mVar, aVar, xVar] [tConApp 0 [mVar], aVar, xVar]) of
        Just (CoSynth l r pf) | l == TFam 3 [tConApp 0 [mVar], aVar, xVar] && r == expectedRhs && coSize pf > 0 -> pure ()
        _ -> fail "CFamilyIdx failed on PureOp (IdentityT m) a x"
    case coSynth sig NoRoles ctx (CoFamilyCong 3 [CoRefl mVar, CoRefl aVar, CoRefl xVar]) of
        Just (CoSynth l r pf) | l == TFam 3 [mVar, aVar, xVar] && r == TFam 3 [mVar, aVar, xVar] && coSize pf > 0 -> pure ()
        _ -> fail "CFamilyIdxCong failed on PureOp m a x"
    -- 4. End-to-end $fLawfulMonadIdentityT2-shaped term (dictionary projection + PureOp neutral index + IdentityTW).
    let mPureWIdentityT =
            ETLam
                ModeP
                kF
                ( ELam
                    ModeP
                    TMultMany
                    (tConApp 6 [TVar 0])
                    ( ETLam
                        ModeP
                        kType
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            (TVar 0)
                            ( ECase
                                TMultMany
                                (EVar 2)
                                (tConApp 4 [TVar 3, TVar 1, TPro 2 0 [TVar 3, TVar 1] [TFam 3 [TVar 3, TVar 1, TVar 0]]])
                                [ ELam
                                    ModeP
                                    TMultMany
                                    ( TAll
                                        ModeP
                                        unmatchableTy
                                        kType
                                        (TPi ModeP Required TMultMany (TVar 0) (TFam 5 [TVar 5, TVar 1, TFam 3 [TVar 5, TVar 1, TVar 0]]))
                                    )
                                    ( ECon
                                        4
                                        0
                                        [TVar 4, TVar 2, TPro 2 0 [TVar 4, TVar 2] [TFam 3 [TVar 4, TVar 2, TVar 1]]]
                                        [TagTyK, TagCo, TagTm]
                                        [TFam 3 [TVar 4, TVar 2, TVar 1]]
                                        [RANom (CoRefl (TPro 2 0 [TVar 4, TVar 2] [TFam 3 [TVar 4, TVar 2, TVar 1]]))]
                                        [EApp (ETApp (EVar 0) (TVar 2)) (EVar 1)]
                                    )
                                ]
                            )
                        )
                    )
                )
        expectedMPureWType =
            TAll
                ModeP
                unmatchableTy
                kF
                ( tArrLifted
                    ModeP
                    unmatchableTy
                    TMultMany
                    (tConApp 6 [TVar 0])
                    ( TAll
                        ModeP
                        unmatchableTy
                        kType
                        ( TPi
                            ModeP
                            Required
                            TMultMany
                            (TVar 0)
                            (tConApp 4 [TVar 2, TVar 1, TPro 2 0 [TVar 2, TVar 1] [TFam 3 [TVar 2, TVar 1, TVar 0]]])
                        )
                    )
                )
    case checkClosed sig mPureWIdentityT of
        Just (Checked _ ty pf) | ty == expectedMPureWType && derivSize pf > 0 -> pure ()
        _ -> fail "mPureWIdentityT with dictionary projection and neutral PureOp index rejected"
    -- 5. Type-level lambda with ETy (TFam ...) inside KTm + CStep (SBeta).
    let pureFun = ELam ModeP TMultMany aVar (ETy (TFam 3 [TVar 3, TVar 2, TVar 0]))
        appRedex = EApp pureFun (EVar 0)
        appReduct = ETy (TFam 3 [mVar, aVar, xVar])
    case checkKind sig NoRoles ctx (TTm pureFun) (kVal (tArrLifted ModeP unmatchableTy TMultMany aVar (TFam 1 [mVar, aVar]))) of
        Just _ -> pure ()
        Nothing -> fail "KTm failed on type-level lambda returning ETy (TFam PureOp ...)"
    case coSynth sig NoRoles ctx (CoStep appRedex appReduct) of
        Just (CoSynth l r pf) | l == TTm appRedex && r == TFam 3 [mVar, aVar, xVar] && coSize pf > 0 -> pure ()
        _ -> fail "CStep SBeta failed on type-level lambda with ETy (TFam PureOp ...)"
    -- 5b. Non-reflexive term-application congruence (CoAppE):
    --     (k |> (a -> MonadSpec (IdentityT m) b ~ IdentityTSpec m b)) x
    --       ~ (k x |> (MonadSpec (IdentityT m) b ~ IdentityTSpec m b)).
    -- Extend with b :: Type, k :: a -> MonadSpec (IdentityT m) b, x :: a.
    let appECtx =
            [ ERet (TVar 2) -- x :: a
            , ERet (tArrLifted ModeP unmatchableTy TMultMany (TVar 1) (TFam 1 [tConApp 0 [TVar 2], TVar 0])) -- k :: a -> MonadSpec (IdentityT m) b
            , EType kType -- b :: Type
            , EType kType -- a :: Type
            , EType kF -- m :: Type -> Type
            ]
        mE = TVar 4
        aE = TVar 3
        bE = TVar 2
        kE = EVar 1
        xE = EVar 0
        cSpec = CoFamily 1 0 [mE, bE] [tConApp 0 [mE], bE]
        cArr = CoArr ModeP unmatchableTy (CoRefl TMultMany) (CoRefl aE) cSpec
        castApp = TTm (EApp (ECast kE cArr) xE)
        appCast = TTm (ECast (EApp kE xE) cSpec)
        coAppEBridge = CoTrans (CoAppE (CoSym (CoGRefl (TVar 1) cArr)) (CoRefl (TVar 0))) (CoGRefl (TTm (EApp kE xE)) cSpec)
    case coSynth sig NoRoles appECtx coAppEBridge of
        Just (CoSynth l r pf) | l == castApp && r == appCast && coSize pf > 0 -> pure ()
        _ -> fail "CoAppE failed to bridge (k |> (a -> cSpec)) x ~ (k x |> cSpec)"
    -- Negative control: CoAppE rejects applying a non-function term.
    let badCoAppE = CoAppE (CoRefl (TVar 0)) (CoRefl (TVar 0))
    unless (isNothing (coSynth sig NoRoles appECtx badCoAppE)) $
        fail "CoAppE accepted non-function head application"
    -- 6. Negative controls (9 rejections).
    let badRuntimeETy = ETLam ModeP kF (ETLam ModeP kType (ELam ModeP TMultMany (TVar 0) (ETy (TFam 3 [TVar 2, TVar 1, TVar 0]))))
    unless (isNothing (checkClosed sig badRuntimeETy)) $
        fail "Runtime checkClosed accepted ETy (TFam ...)"
    unless (isNothing (checkKind sig NoRoles ctx (TFam 3 [mVar, aVar, xVar]) kType)) $
        fail "KFamily accepted MkIdxFamilyDecl at KType"
    let badResSig = [identityTDecl, monadSpecDecl, identityTSpecDecl, MkIdxFamilyDecl pureOpParams (TCon 0) OpenEquations []]
    unless (isNothing (wfSig badResSig)) $
        fail "wfSig accepted MkIdxFamilyDecl with non-KType result"
    let badRhsRule = MkFamilyRule pureOpParams [Constructor 0 [Capture], Capture, Capture] (TTm (EMatch Matchable))
        badRhsSig = [identityTDecl, monadSpecDecl, identityTSpecDecl, MkIdxFamilyDecl pureOpParams pureOpRes OpenEquations [badRhsRule]]
    unless (isNothing (wfSig badRhsSig)) $
        fail "wfSig accepted MkIdxFamilyDecl with ill-kinded rule RHS"
    let overlapSig = [identityTDecl, monadSpecDecl, identityTSpecDecl, MkIdxFamilyDecl pureOpParams pureOpRes OpenEquations [pureOpRule, pureOpRule]]
    unless (isNothing (wfSig overlapSig)) $
        fail "wfSig accepted overlapping OpenEquations MkIdxFamilyDecl"
    tok <- maybe (fail "valid token rejected") pure (linkRegistryToken (RegistryToken [7] pureOpParams) (RegistryToken [7] pureOpParams))
    let badRegSig = [identityTDecl, monadSpecDecl, identityTSpecDecl, MkIdxFamilyDecl pureOpParams pureOpRes (RegisteredNeutral tok) [pureOpRule]]
    unless (isNothing (wfSig badRegSig)) $
        fail "wfSig accepted MkIdxFamilyDecl RegisteredNeutral with executable rules"
    unless (isNothing (coSynth sig NoRoles ctx (CoFamily 3 0 [mVar, aVar, xVar] [mVar, aVar, xVar]))) $
        fail "CFamilyIdx accepted forged LHS"
    unless (isNothing (coSynth sig NoRoles ctx (CoFamily 3 1 [mVar, aVar, xVar] [tConApp 0 [mVar], aVar, xVar]))) $
        fail "CFamilyIdx accepted out-of-range branch index"
    -- 7. DuringValidation (wfSig) CFamilyIdx RHS synthesis (positive + negative controls).
    let tagDecl =
            MkDecl
                [kF, kType, kVal (TFam 1 [tConApp 0 [TVar 1], TVar 0])]
                [MkCon []]
        pureOpCo = CoFamily 3 0 [TVar 2, TVar 1, TVar 0] [tConApp 0 [TVar 2], TVar 1, TVar 0]
        -- Positive 1: MkIdxFamilyDecl rule using CoCon over CFamilyIdx (RightEnd).
        castOpRes = tConApp 7 [TVar 2, TVar 1, pureOpRhs]
        castOpRhs =
            TTm
                ( ECast
                    (ECon 7 0 [TVar 2, TVar 1, TFam 3 [tConApp 0 [TVar 2], TVar 1, TVar 0]] [] [] [] [])
                    (CoCon 7 [CoRefl (TVar 2), CoRefl (TVar 1), pureOpCo])
                )
        castOpDecl =
            MkIdxFamilyDecl
                pureOpParams
                castOpRes
                OpenEquations
                [MkFamilyRule pureOpParams [Capture, Capture, Capture] castOpRhs]
        -- Positive 2: MkIdxFamilyDecl rule using CoApp + CoSym over CFamilyIdx (LeftEnd).
        symOpRes = tConApp 7 [TVar 2, TVar 1, TFam 3 [tConApp 0 [TVar 2], TVar 1, TVar 0]]
        symOpRhs =
            TTm
                ( ECast
                    (ECon 7 0 [TVar 2, TVar 1, pureOpRhs] [] [] [] [])
                    (CoApp (CoRefl (tConApp 7 [TVar 2, TVar 1])) (CoSym pureOpCo))
                )
        symOpDecl =
            MkIdxFamilyDecl
                pureOpParams
                symOpRes
                OpenEquations
                [MkFamilyRule pureOpParams [Capture, Capture, Capture] symOpRhs]
        wfValSig = sig ++ [tagDecl, castOpDecl, symOpDecl]
    case wfSig wfValSig of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "wfSig rejected valid CFamilyIdx (CoCon / CoApp / CoSym) inside signature declarations"
    -- Negative 1: mismatched target kind on CFamilyIdx inside CoApp during wfSig.
    let badTagDecl = MkDecl [kF, kType, kVal TMatchability] [MkCon []]
        badKindOpDecl =
            MkIdxFamilyDecl
                pureOpParams
                (tConApp 7 [TVar 2, TVar 1, TTm (EMatch Matchable)])
                OpenEquations
                [ MkFamilyRule
                    pureOpParams
                    [Capture, Capture, Capture]
                    ( TTm
                        ( ECast
                            (ECon 7 0 [TVar 2, TVar 1, TTm (EMatch Matchable)] [] [] [] [])
                            (CoApp (CoRefl (tConApp 7 [TVar 2, TVar 1])) pureOpCo)
                        )
                    )
                ]
    unless (isNothing (wfSig (sig ++ [badTagDecl, badKindOpDecl]))) $
        fail "wfSig accepted mismatched-kind CFamilyIdx inside CoApp"
    -- Negative 2: forged LHS on CFamilyIdx inside a declaration during wfSig.
    let forgedCo = CoFamily 3 0 [TVar 2, TVar 1, TVar 0] [TVar 2, TVar 1, TVar 0]
        forgedOpDecl =
            MkIdxFamilyDecl
                pureOpParams
                castOpRes
                OpenEquations
                [ MkFamilyRule
                    pureOpParams
                    [Capture, Capture, Capture]
                    ( TTm
                        ( ECast
                            (ECon 7 0 [TVar 2, TVar 1, TFam 3 [tConApp 0 [TVar 2], TVar 1, TVar 0]] [] [] [] [])
                            (CoCon 7 [CoRefl (TVar 2), CoRefl (TVar 1), forgedCo])
                        )
                    )
                ]
    unless (isNothing (wfSig (sig ++ [tagDecl, forgedOpDecl]))) $
        fail "wfSig accepted forged LHS CFamilyIdx inside declaration"
    -- Negative 3: out-of-range branch index on CFamilyIdx inside a declaration during wfSig.
    let oobCo = CoFamily 3 1 [TVar 2, TVar 1, TVar 0] [tConApp 0 [TVar 2], TVar 1, TVar 0]
        oobOpDecl =
            MkIdxFamilyDecl
                pureOpParams
                castOpRes
                OpenEquations
                [ MkFamilyRule
                    pureOpParams
                    [Capture, Capture, Capture]
                    ( TTm
                        ( ECast
                            (ECon 7 0 [TVar 2, TVar 1, TFam 3 [tConApp 0 [TVar 2], TVar 1, TVar 0]] [] [] [] [])
                            (CoCon 7 [CoRefl (TVar 2), CoRefl (TVar 1), oobCo])
                        )
                    )
                ]
    unless (isNothing (wfSig (sig ++ [tagDecl, oobOpDecl]))) $
        fail "wfSig accepted out-of-range CFamilyIdx branch inside declaration"
    -- Negative 4: unguarded self-cyclic CFamilyIdx at the same argument mask must fail closed.
    let selfTagDecl = MkDecl [kF, kType, kVal (TFam 1 [TVar 1, TVar 0])] [MkCon []]
        selfCycCo = CoFamily 8 0 [TVar 2, TVar 1, TVar 0] [TVar 2, TVar 1, TVar 0]
        selfCycDecl =
            MkIdxFamilyDecl
                pureOpParams
                (tConApp 7 [TVar 2, TVar 1, TFam 8 [TVar 2, TVar 1, TVar 0]])
                OpenEquations
                [ MkFamilyRule
                    pureOpParams
                    [Capture, Capture, Capture]
                    ( TTm
                        ( ECast
                            (ECon 7 0 [TVar 2, TVar 1, TFam 8 [TVar 2, TVar 1, TVar 0]] [] [] [] [])
                            (CoCon 7 [CoRefl (TVar 2), CoRefl (TVar 1), CoSym selfCycCo])
                        )
                    )
                ]
    unless (isNothing (wfSig (sig ++ [selfTagDecl, selfCycDecl]))) $
        fail "wfSig accepted unguarded self-cyclic CFamilyIdx inside declaration"
    putStrLn "PASS MkIdxFamilyDecl self-recursive rules, KIdxFamily, CFamilyIdx (including DuringValidation), CStep lambda, mPureWIdentityT, CoAppE, and 13 rejection controls"

-- | Check compound promoted ParamPat arguments, Repeat non-linear LHS patterns, and RCoCod endpoint kinding.
checkParamPatAndRepeatFamily :: IO ()
checkParamPatAndRepeatFamily = do
    let unit = TCon 0
        bool = TCon 1
        unitVal = TPro 0 0 [] []
        trueVal = TPro 1 0 [] []
        pair a b = tConApp 2 [a, b]
        eitherTy a b = tConApp 3 [a, b]
        funU a b = tArrLifted ModeP unmatchableTy TMultMany a b
        kF = KFun matchableTy kType kType
        unitDecl = MkDecl [] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        pairDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar 1), SField TMultMany (TVar 1)]]
        eitherDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar 1)], MkCon [SField TMultMany (TVar 0)]]
        passAccParams =
            [ kType
            , kType
            , kVal (pair (pair (TVar 1) (funU (TVar 0) (TVar 0))) (TVar 0))
            ]
        passAccBinds =
            [ kType
            , kType
            , kVal (TVar 1)
            , kVal (funU (TVar 1) (TVar 1))
            , kVal (TVar 2)
            ]
        arrWW = PArr ModeP (PMatch Unmatchable) PMultMany (PVar 3) (PVar 3)
        passAccPat =
            Promoted
                2
                0
                [PCon 2 [PVar 4, arrWW], PVar 3]
                [ Promoted 2 0 [PVar 4, arrWW] [Capture, Capture]
                , Capture
                ]
        passAccDecl =
            MkFamilyDecl
                passAccParams
                ClosedEquations
                [MkFamilyRule passAccBinds [Capture, Capture, passAccPat] (TVar 4)]
        throwOpDecl =
            MkFamilyDecl
                [kType, kF]
                OpenEquations
                [ MkFamilyRule [kType] [Capture, Constructor 3 [Repeat 0]] (TVar 0)
                , MkFamilyRule [kType] [Capture, Constructor 2 [Repeat 0]] (TVar 0)
                ]
        sameDecl =
            MkFamilyDecl
                [kType, kType]
                ClosedEquations
                [ MkFamilyRule [kType] [Capture, Repeat 0] (TVar 0)
                , MkFamilyRule [kType, kType] [Capture, Capture] unit
                ]
        baseDecls = [unitDecl, boolDecl, pairDecl, eitherDecl]
        sig = baseDecls ++ [passAccDecl, throwOpDecl, sameDecl]
        yes s g msg co l r = case coSynth s NoRoles g co of
            Just (CoSynth a b pf) | a == l && b == r && coSize pf > 0 -> pure ()
            _ -> fail msg
        no s g msg co = unless (isNothing (coSynth s NoRoles g co)) (fail msg)
        noWf s msg = unless (isNothing (wfSig s)) (fail msg)
    case wfSig sig of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "ParamPat + Repeat signature rejected by wfSig"
    -- 1. Compound ParamPat reduction and mismatch rejection.
    let idBool = TTm (ELam ModeP TMultMany bool (EVar 0))
        innerPair = TPro 2 0 [unit, funU bool bool] [unitVal, idBool]
        outerPair = TPro 2 0 [pair unit (funU bool bool), bool] [innerPair, trueVal]
        passArgs = [unit, bool, outerPair]
        passCaps = [unit, bool, unitVal, idBool, trueVal]
    yes sig [] "compound ParamPat PassAcc reduction" (CoFamily 4 0 passCaps passArgs) (TFam 4 passArgs) unit
    let badOuterPair = TPro 2 0 [pair bool (funU bool bool), bool] [TPro 2 0 [bool, funU bool bool] [trueVal, idBool], trueVal]
    no sig [] "ParamPat accepted mismatched promoted type arg" (CoFamily 4 0 passCaps [unit, bool, badOuterPair])
    unless (developAt sig 4 (map eraseTy passArgs) (map eraseTy passArgs) == eraseTy unit) $
        fail "developAt did not contract compound ParamPat family"
    -- 2. Open Repeat family reduction and non-linear mismatch rejection.
    yes sig [] "open Repeat Either branch" (CoFamily 5 0 [bool] [bool, tConApp 3 [bool]]) (TFam 5 [bool, tConApp 3 [bool]]) bool
    yes sig [] "open Repeat Pair branch" (CoFamily 5 1 [unit] [unit, tConApp 2 [unit]]) (TFam 5 [unit, tConApp 2 [unit]]) unit
    no sig [] "open Repeat accepted mismatched repeated arguments" (CoFamily 5 0 [bool] [bool, tConApp 3 [unit]])
    no sig [] "open Repeat accepted mismatched second branch" (CoFamily 5 1 [unit] [unit, tConApp 2 [bool]])
    unless (developAt sig 5 (map eraseTy [bool, tConApp 3 [bool]]) (map eraseTy [bool, tConApp 3 [bool]]) == eraseTy bool) $
        fail "developAt did not contract open Repeat family"
    -- 3. Closed Repeat family fires when equal, refuses mismatch, and refuses skipping Repeat to fallback.
    yes sig [] "closed Repeat equal branch" (CoFamily 6 0 [bool] [bool, bool]) (TFam 6 [bool, bool]) bool
    no sig [] "closed Repeat accepted unequal arguments on branch 0" (CoFamily 6 0 [bool] [bool, unit])
    no sig [] "closed Repeat skipped Repeat branch to fallback" (CoFamily 6 1 [bool, unit] [bool, unit])
    -- 4. wfSig rejection controls: overlapping open Repeat, out-of-scope Repeat, out-of-scope PVar, ill-kinded Repeat.
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType]
                    OpenEquations
                    [ MkFamilyRule [kType] [Capture, Repeat 0] (TVar 0)
                    , MkFamilyRule [] [Constructor 0 [], Constructor 1 []] unit
                    ]
               ]
        )
        "overlapping open Repeat family accepted"
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType]
                    ClosedEquations
                    [MkFamilyRule [kType] [Capture, Repeat 1] (TVar 0)]
               ]
        )
        "out-of-scope Repeat accepted"
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kVal (pair unit unit)]
                    ClosedEquations
                    [MkFamilyRule [kType, kVal unit, kVal unit] [Capture, Promoted 2 0 [PVar 9, PVar 0] [Capture, Capture]] unit]
               ]
        )
        "out-of-scope ParamPat PVar accepted"
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kVal unit]
                    ClosedEquations
                    [MkFamilyRule [kType] [Capture, Repeat 0] (TVar 0)]
               ]
        )
        "ill-kinded Repeat accepted"
    -- 5. RCoCod / RCoDom representational endpoint kinding through RCoTrans + RCoAll + RCoInst.
    let allArr = TAll ModeP unmatchableTy kType (funU (TVar 0) (TVar 0))
        rcoAllArr = RCoAll ModeP unmatchableTy kType (RCoArr ModeP unmatchableTy (CoRefl TMultMany) (RCoRefl (TVar 0)) (RCoRefl (TVar 0)))
        rcoTrans = RCoTrans rcoAllArr (RCoRefl allArr)
        rcoInst = RCoInst rcoTrans unit
        unitCon = ECon 0 0 [] [] [] [] []
    case checkClosed sig (ECastR unitCon (RCoCod rcoInst)) of
        Just (Checked _ t pf) | t == unit && derivSize pf > 0 -> pure ()
        _ -> fail "ECastR with RCoCod (RCoInst (RCoTrans (RCoAll ...))) rejected"
    case checkClosed sig (ECastR unitCon (RCoDom rcoInst)) of
        Just (Checked _ t pf) | t == unit && derivSize pf > 0 -> pure ()
        _ -> fail "ECastR with RCoDom (RCoInst (RCoTrans (RCoAll ...))) rejected"
    -- Keep eitherTy used for readability.
    unless (eitherTy unit bool == tConApp 3 [unit, bool]) (fail "eitherTy helper mismatch")
    putStrLn "PASS ParamPat promoted args, Repeat non-linear LHS, RCoCod/RCoDom endpoint kinding, and 8 rejection controls"

-- | Check promoted GADT family patterns, mixed vanilla+GADT apartness, and rejection controls.
checkPromotedGadtFamily :: IO ()
checkPromotedGadtFamily = do
    let unit = TCon 0
        bool = TCon 1
        unitVal = TPro 0 0 [] []
        trueVal = TPro 1 0 [] []
        maybeTy a = tConApp 2 [a]
        nothingVal a = TPro 2 0 [a] []
        homTy a b = tConApp 3 [a, b]
        unitDecl = MkDecl [] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        maybeDecl = MkDecl [kType] [MkCon [], MkCon [SField TMultMany (TVar 0)]]
        -- Hom a b:
        --   0: HomId :: Hom a a
        --   1: HomComp :: forall c. Hom c b -> Hom a c -> Hom a b
        --   2: HomMapMaybe :: forall x y. Hom x y -> Hom (Maybe x) (Maybe y)
        --   3: HomConst :: b -> Hom a b (vanilla constructor in the same datatype)
        homDecl =
            MkDecl
                [kType, kType]
                [ MkCon [SEq kType kType (MkEqn (TVar 0) (TVar 1))]
                , MkCon
                    [ SEx kType
                    , SField TMultMany (homTy (TVar 0) (TVar 1))
                    , SField TMultMany (homTy (TVar 3) (TVar 1))
                    ]
                , MkCon
                    [ SEx kType
                    , SEx kType
                    , SEq kType kType (MkEqn (TVar 3) (maybeTy (TVar 1)))
                    , SEq kType kType (MkEqn (TVar 3) (maybeTy (TVar 1)))
                    , SField TMultMany (homTy (TVar 3) (TVar 2))
                    ]
                , MkCon [SField TMultMany (TVar 0)]
                ]
        evalParams = [kType, kType, kVal (homTy (TVar 1) (TVar 0)), kVal (TVar 2)]
        evalRes = TVar 2
        -- Branch 0: EvalHom a a HomId x = x
        -- Captures: [a (1), x (0)]
        rId =
            MkFamilyRule
                [kType, kVal (TVar 0)]
                [ Capture
                , Repeat 1
                , PromotedGadt 3 0 [PVar 1, PVar 1] [GSlotEq (PVar 1)]
                , Capture
                ]
                (TVar 0)
        -- Branch 1: EvalHom a b (HomComp @c g f) x = EvalHom c b g (EvalHom a c f x)
        -- Captures: [a (5), b (4), c (3), g (2), f (1), x (0)]
        rComp =
            MkFamilyRule
                [ kType
                , kType
                , kType
                , kVal (homTy (TVar 0) (TVar 1))
                , kVal (homTy (TVar 3) (TVar 1))
                , kVal (TVar 4)
                ]
                [ Capture
                , Capture
                , PromotedGadt 3 1 [PVar 5, PVar 4] [GSlotEx ExTagTy Capture, GSlotField Capture, GSlotField Capture]
                , Capture
                ]
                (TFam 4 [TVar 3, TVar 4, TVar 2, TFam 4 [TVar 5, TVar 3, TVar 1, TVar 0]])
        -- Branch 2: EvalHom (Maybe x) (Maybe y) (HomMapMaybe @x @y m) Nothing = Nothing
        -- Captures: [x (2), y (1), m (0)]
        rMapNothing =
            MkFamilyRule
                [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                [ Constructor 2 [Capture]
                , Constructor 2 [Capture]
                , PromotedGadt
                    3
                    2
                    [PCon 2 [PVar 2], PCon 2 [PVar 1]]
                    [ GSlotEx ExTagTy (Repeat 2)
                    , GSlotEx ExTagTy (Repeat 1)
                    , GSlotEq (PCon 2 [PVar 2])
                    , GSlotEq (PCon 2 [PVar 1])
                    , GSlotField Capture
                    ]
                , Promoted 2 0 [PVar 2] []
                ]
                (nothingVal (TVar 1))
        -- Branch 3: EvalHom a b (HomConst y) x = y (vanilla Promoted in same closed family)
        -- Captures: [a (3), b (2), y (1), x (0)]
        rConst =
            MkFamilyRule
                [kType, kType, kVal (TVar 0), kVal (TVar 2)]
                [ Capture
                , Capture
                , Promoted 3 3 [PVar 3, PVar 2] [Capture]
                , Capture
                ]
                (TVar 1)
        evalDecl = MkIdxFamilyDecl evalParams evalRes ClosedEquations [rId, rComp, rMapNothing, rConst]
        -- Open family mixing PromotedGadt (tag 0) and vanilla Promoted (tag 3) on Hom.
        openMixedDecl =
            MkFamilyDecl
                [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                OpenEquations
                [ MkFamilyRule
                    [kType]
                    [Capture, Repeat 0, PromotedGadt 3 0 [PVar 0, PVar 0] [GSlotEq (PVar 0)]]
                    unit
                , MkFamilyRule
                    [kType, kType, kVal (TVar 0)]
                    [Capture, Capture, Promoted 3 3 [PVar 2, PVar 1] [Capture]]
                    bool
                ]
        baseDecls = [unitDecl, boolDecl, maybeDecl, homDecl]
        sig = baseDecls ++ [evalDecl, openMixedDecl]
        yes msg co l r = case coSynth sig NoRoles [] co of
            Just (CoSynth a b pf) | a == l && b == r && coSize pf > 0 -> pure ()
            _ -> fail msg
        no msg co = unless (isNothing (coSynth sig NoRoles [] co)) (fail msg)
        noWf s msg = unless (isNothing (wfSig s)) (fail msg)
    case wfSig sig of
        Just wf | wfSigSize wf > 0 -> pure ()
        _ -> fail "PromotedGadt signature rejected by wfSig"
    let homId a = TTm (ECon 3 0 [a, a] [TagCo] [] [RANom (CoRefl a)] [])
        homComp a c b g f = TTm (ECon 3 1 [a, b] [TagTy, TagTm, TagTm] [c] [] [unreflect g, unreflect f])
        homMapMaybe x y m =
            TTm
                ( ECon
                    3
                    2
                    [maybeTy x, maybeTy y]
                    [TagTy, TagTy, TagCo, TagCo, TagTm]
                    [x, y]
                    [RANom (CoRefl (maybeTy x)), RANom (CoRefl (maybeTy y))]
                    [unreflect m]
                )
        homConst a b y = TPro 3 3 [a, b] [y]
        idUnit = homId unit
        constUnitBool = homConst unit bool trueVal
        compVal = homComp unit unit bool constUnitBool idUnit
        mapVal = homMapMaybe unit bool constUnitBool
    -- 1. All 4 closed branches of EvalHom reduce and developAt contracts each one.
    yes "EvalHom HomId" (CoFamily 4 0 [unit, unitVal] [unit, unit, idUnit, unitVal]) (TFam 4 [unit, unit, idUnit, unitVal]) unitVal
    yes
        "EvalHom HomComp"
        (CoFamily 4 1 [unit, bool, unit, constUnitBool, idUnit, unitVal] [unit, bool, compVal, unitVal])
        (TFam 4 [unit, bool, compVal, unitVal])
        (TFam 4 [unit, bool, constUnitBool, TFam 4 [unit, unit, idUnit, unitVal]])
    yes
        "EvalHom HomMapMaybe Nothing"
        (CoFamily 4 2 [unit, bool, constUnitBool] [maybeTy unit, maybeTy bool, mapVal, nothingVal unit])
        (TFam 4 [maybeTy unit, maybeTy bool, mapVal, nothingVal unit])
        (nothingVal bool)
    yes
        "EvalHom vanilla HomConst after PromotedGadt branches"
        (CoFamily 4 3 [unit, bool, trueVal, unitVal] [unit, bool, constUnitBool, unitVal])
        (TFam 4 [unit, bool, constUnitBool, unitVal])
        trueVal
    unless (developAt sig 4 (map eraseTy [unit, unit, idUnit, unitVal]) (map eraseTy [unit, unit, idUnit, unitVal]) == eraseTy unitVal) $
        fail "developAt failed on EvalHom HomId"
    unless (developAt sig 4 (map eraseTy [maybeTy unit, maybeTy bool, mapVal, nothingVal unit]) (map eraseTy [maybeTy unit, maybeTy bool, mapVal, nothingVal unit]) == eraseTy (nothingVal bool)) $
        fail "developAt failed on EvalHom HomMapMaybe Nothing"
    unless (developAt sig 4 (map eraseTy [unit, bool, constUnitBool, unitVal]) (map eraseTy [unit, bool, constUnitBool, unitVal]) == eraseTy trueVal) $
        fail "developAt failed on EvalHom HomConst"
    -- 2. Open family mixing PromotedGadt and vanilla Promoted reduces both branches.
    yes "OpenMixed HomId" (CoFamily 5 0 [unit] [unit, unit, idUnit]) (TFam 5 [unit, unit, idUnit]) unit
    yes "OpenMixed HomConst" (CoFamily 5 1 [unit, bool, trueVal] [unit, bool, constUnitBool]) (TFam 5 [unit, bool, constUnitBool]) bool
    -- 3. Negative controls (8 rejections).
    no "EvalHom skipped HomId onto HomConst" (CoFamily 4 3 [unit, unit, unitVal, unitVal] [unit, unit, idUnit, unitVal])
    no
        "EvalHom accepted mismatched Repeat existential"
        ( CoFamily
            4
            2
            [bool, bool, homConst bool bool trueVal]
            [maybeTy unit, maybeTy bool, mapVal, nothingVal unit]
        )
    -- Vanilla constructor encoded as PromotedGadt must fail KTm (reflect e :~: TTm e).
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                    ClosedEquations
                    [MkFamilyRule [kType, kType, kVal (TVar 0)] [Capture, Capture, PromotedGadt 3 3 [PVar 2, PVar 1] [GSlotField Capture]] unit]
               ]
        )
        "vanilla constructor encoded via PromotedGadt accepted"
    -- Wrong ExSlotTag must fail slotOrder check.
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                    ClosedEquations
                    [ MkFamilyRule
                        [kType, kType, kType, kVal (homTy (TVar 0) (TVar 1)), kVal (homTy (TVar 3) (TVar 1))]
                        [Capture, Capture, PromotedGadt 3 1 [PVar 4, PVar 3] [GSlotEx ExTagTyK Capture, GSlotField Capture, GSlotField Capture]]
                        unit
                    ]
               ]
        )
        "PromotedGadt with wrong ExSlotTag accepted"
    -- Wrong GSlotEq type must fail TyCon equality check.
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                    ClosedEquations
                    [MkFamilyRule [kType] [Capture, Repeat 0, PromotedGadt 3 0 [PVar 0, PVar 0] [GSlotEq (PCon 0 [])]] unit]
               ]
        )
        "PromotedGadt with wrong GSlotEq type accepted"
    -- Missing GSlotEq slot must fail slotOrder check.
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                    ClosedEquations
                    [MkFamilyRule [kType] [Capture, Repeat 0, PromotedGadt 3 0 [PVar 0, PVar 0] []] unit]
               ]
        )
        "PromotedGadt with missing GSlotEq accepted"
    -- Overlapping open PromotedGadt rules must fail consistentRules.
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                    OpenEquations
                    [ MkFamilyRule [kType] [Capture, Repeat 0, PromotedGadt 3 0 [PVar 0, PVar 0] [GSlotEq (PVar 0)]] unit
                    , MkFamilyRule [kType] [Capture, Repeat 0, PromotedGadt 3 0 [PVar 0, PVar 0] [GSlotEq (PVar 0)]] bool
                    ]
               ]
        )
        "overlapping open PromotedGadt rules accepted"
    -- Out-of-scope Repeat inside GSlotEx must fail wfSig.
    noWf
        ( baseDecls
            ++ [ MkFamilyDecl
                    [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                    ClosedEquations
                    [ MkFamilyRule
                        [kType, kType, kVal (homTy (TVar 1) (TVar 0))]
                        [ Constructor 2 [Capture]
                        , Constructor 2 [Capture]
                        , PromotedGadt
                            3
                            2
                            [PCon 2 [PVar 2], PCon 2 [PVar 1]]
                            [ GSlotEx ExTagTy (Repeat 9)
                            , GSlotEx ExTagTy (Repeat 1)
                            , GSlotEq (PCon 2 [PVar 2])
                            , GSlotEq (PCon 2 [PVar 1])
                            , GSlotField Capture
                            ]
                        ]
                        unit
                    ]
               ]
        )
        "out-of-scope Repeat inside GSlotEx accepted"
    putStrLn "PASS PromotedGadt closed/open families, mixed vanilla+GADT apartness, and 8 rejection controls"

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
import DHCore.Dep.Typing (Entry (EType))
import DHCore.Dep.Untyped (U (..))
import Data.Maybe (isNothing)

checkFamilyKernel :: IO ()
checkFamilyKernel = do
    let bool = TCon 0
        other = TCon 1
        family = 2
        args = [KType]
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
    unless (isNothing (checkKind sig NoRoles [] (TCon family) KType)) (fail "family accepted as rigid constructor")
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

-- | Scope capture kinds in source order and check the exact axiom substitution.
checkFamilyCaptureOrder :: IO ()
checkFamilyCaptureOrder = do
    let bool = TCon 0
        char = TCon 1
        dataDecl = MkDecl [] [MkCon []]
        captures = [Capture, Capture]
        kindArgs = [KType, KTy (TVar 0)]
        dependent = MkFamilyDecl kindArgs OpenEquations [MkFamilyRule kindArgs captures TMatchability]
        escaped = MkFamilyDecl kindArgs OpenEquations [MkFamilyRule (reverse kindArgs) captures TMatchability]
        firstArgs = [KType, KType]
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
        pairDecl = MkDecl [KType, KType] [MkCon [SField TMultMany (TVar 1), SField TMultMany (TVar 1)]]
        eitherDecl = MkDecl [KType, KType] [MkCon [SField TMultMany (TVar 1)], MkCon [SField TMultMany (TVar 0)]]
        decls =
            [ MkDecl [] [MkCon [], MkCon []]
            , MkDecl [] [MkCon [SField TMultMany bit], MkCon [formSlot, formSlot], MkCon [formSlot, formSlot], MkCon [formSlot, formSlot]]
            , MkDecl [] [MkCon []]
            , MkDecl [] []
            , pairDecl
            , eitherDecl
            , MkDecl [KType] [MkCon []]
            ]
        matchKind = KTy TMatchability
        formKind = KTy form
        args = [matchKind, formKind]
        branch pat rhs = MkFamilyRule [matchKind] [Capture, pat] rhs
        branch2 tag rhs = MkFamilyRule [matchKind, formKind, formKind] [Capture, Promoted 1 tag [Capture, Capture]] rhs
        yesPattern = Promoted 1 0 [Promoted 0 0 []]
        noPattern = Promoted 1 0 [Promoted 0 1 []]
        first = branch yesPattern unit
        second = branch noPattern void
        both = branch2 1 (pair (holds flag (TVar 1)) (holds flag (TVar 0)))
        one = branch2 2 (either (holds flag (TVar 1)) (holds flag (TVar 0)))
        implies = branch2 3 (TArr ModeP (TVar 2) TMultMany (holds (TVar 2) (TVar 1)) (holds (TVar 2) (TVar 0)))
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
    witness sig [] "BImp captures" (CoFamily 7 4 [flag, yesForm, noForm] (argsOf (binary 3))) (rightOf (binary 3)) (TArr ModeP flag TMultMany (rightOf yesForm) (rightOf noForm))
    witness openSig [] "disjoint open promoted equation" (CoFamily 7 1 [flag] (argsOf noForm)) (rightOf noForm) void
    witness prioritySig [] "known nested mismatch enables fallback" (CoFamily 7 1 (argsOf noForm) (argsOf noForm)) (rightOf noForm) void
    let unknown = ctor 1 0 [TVar 0]
    reject prioritySig [EType (KTy bit)] "unknown earlier branch enabled fallback" (CoFamily 7 1 (argsOf unknown) (argsOf unknown))
    reject prioritySig [] "matching earlier branch enabled fallback" (CoFamily 7 1 (argsOf yesForm) (argsOf yesForm))
    reject sig [] "wrong promoted constructor tag selected" (CoFamily 7 0 [flag] (argsOf noForm))
    reject sig [] "wrong promoted declaration selected" (CoFamily 7 0 [flag] (argsOf (ctor 0 0 [])))
    reject sig [] "wrong promoted constructor arity accepted" (CoFamily 7 0 [flag] (argsOf (ctor 1 0 [])))
    reject sig [] "captures were accepted in reverse order" (CoFamily 7 2 [flag, noForm, yesForm] (argsOf (binary 1)))
    noWf (decls ++ [MkFamilyDecl args OpenEquations [first, first]]) "overlapping promoted equations accepted"
    noWf (decls ++ [MkFamilyDecl [KTy (tConApp 6 [bit])] ClosedEquations [MkFamilyRule [] [Promoted 6 0 []] unit]]) "parameterized promotion accepted without parameters"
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
        params = [KType, KTy (TVar 0)]
        rawToken = RegistryToken [1, 2, 3] params
        otherCode = RegistryToken [1, 2, 4] params
        otherHeader = RegistryToken [1, 2, 3] [KType]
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
    unless (isNothing (wfSig [unitDecl, MkFamilyDecl [KType] (RegisteredNeutral token) []])) $
        fail "RegisteredNeutral with mismatched parameter header accepted by wfSig"
    case checkKind sig NoRoles [] (TFam 1 [unit, unitVal]) KType of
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
    unless (isNothing (checkKind sig NoRoles [] (TCon 1) KType)) $
        fail "RegisteredNeutral accepted as rigid constructor"
    unless (isNothing (checkRCoClosed sig (RCoCon 1 [RANom (CoRefl unit), RANom (CoRefl unitVal)]))) $
        fail "RegisteredNeutral accepted representational constructor congruence"
    let erasedArgs = [eraseTy unit, eraseTy unitVal]
    unless (developAt [unitDecl, MkFamilyDecl params (RegisteredNeutral token) [dummyRule]] 1 erasedArgs erasedArgs == UFam 1 erasedArgs) $
        fail "developAt reduced a RegisteredNeutral family"
    putStrLn "PASS RegisteredNeutral kernel formation, congruence, newtype wrapping, and 9 rejection controls"

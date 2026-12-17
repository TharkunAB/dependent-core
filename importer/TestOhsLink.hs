{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | GHC-free test driver for named multi-module @.ohs@ linking
("DHCoreHost.Link").

Exercises:
1. Non-prefix named declaration remapping and cross-module evaluation.
2. Structural twin separation (distinct datatypes with identical 'Decl' shapes).
3. Cross-module 'OhsTransparent' unfolding through 'SlotEq' and 'CoVar'.
4. Diamond module graphs, reordered independent @--dep@ lists, bundled non-@.ohs@
   declaration deduplication, and conflicting bundled declaration rejection.
5. Per-item ABI stability:
   - reordering/swapping two upstream bindings of the same type;
   - adding/editing unrelated upstream bindings or datatypes;
   - editing an opaque ('OhsVerified') proof body of the same type;
   - editing a transparent ('OhsTransparent') body (fails 'SlotEq' consumer,
     succeeds 'SlotVal'-only consumer);
   - advisory fields outside ABI hashes;
   - 3-module chain ABI mismatch propagation.
6. Tamper rejection: disk ABI hash corruption in 'linkOhsModules' and
   kernel rejection of tampered opaque/downstream bodies with
   @ohsKernelChecked = True@.
7. Rejection of older @.ohs@ format versions (v1, v3, and v4).
8. Optional end-to-end verification of exported @DepLinkUp.ohs@ and
   @DepLinkDown.ohs@ artifacts.
-}
module TestOhsLink (main) where

import Control.Monad (foldM, unless, when)
import DHCore.Dep.AlmostDevoid (devoidDec)
import DHCore.Dep.Erase (eraseE)
import DHCore.Dep.EraseThm.Step (eraseTerm, evalRTerm)
import DHCore.Dep.Family.Equation (FamilyRule (..))
import DHCore.Dep.Family.Pattern (ExSlotTag (..), FamilyMode (..), FamilyPat (..), GadtSlotPat (..), ParamPat (..))
import DHCore.Dep.Family.RegistryToken (RegistryToken (..), linkRegistryToken)
import DHCore.Dep.Prim (Binary (BZero), PrimLit (..))
import DHCore.Dep.Prim.Ops (ArithOp (..), BitOp (..), BitWidth (..), CmpOp (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Sig, Slot (..))
import DHCore.Dep.Syntax (
    CloseCoSlot (..),
    CloseCoTarget (..),
    Co (..),
    Expr (..),
    IntWidth (..),
    KCo (..),
    KTyClass (..),
    Kind (..),
    LevityVal (..),
    MatchFlag (..),
    PrimOp1 (..),
    PrimOp2 (..),
    PrimTy (..),
    RArg (..),
    RCo (..),
    RetVis (..),
    ScalarRep (..),
    SizeOrdEv (..),
    SizeOrdRel (..),
    SizeSort (..),
    SizeSubEv (..),
    SlotTag (..),
    SortTyCon (..),
    SubMultCo (..),
    TermMode (..),
    Ty (..),
    adjustCoLamBody,
    adjustFixBody,
    adjustLamBody,
    adjustTLamBody,
    kType,
    kTypeRep,
    kVal,
    primRepTy,
    reflect,
    tArrLifted,
    tConApp,
    typeHeadLifted,
    unmatchableTy,
    unreflect,
 )
import DHCore.DepStep (stepExpr)
import DHCoreHost.CheckedEnv (
    CheckOutcome (..),
    checkAndExtendEnv,
    evalInCheckedEnv,
    extendAssumedInEnv,
    inferInCheckedEnv,
    initCheckedEnv,
    localAssumptions,
 )
import DHCoreHost.FamilyRegistry qualified as R
import DHCoreHost.FamilyRegistry.Code (registryCode)
import DHCoreHost.FamilyRegistry.Header (
    RegisteredResult (..),
    ResolvedHead (..),
    defaultHeaderPrimitives,
    lowerResultType,
    registeredParameters,
    registeredResult,
    validateRegisteredRegistry,
 )
import DHCoreHost.Link (
    LinkedModule (..),
    LinkedOhs (..),
    LinkedUpstream (..),
    bindingSlotWidth,
    bundleLinkedOhs,
    checkLinkedOhs,
    checkLinkedOhsWithRefs,
    discoverOhsDeps,
    discoverOhsWith,
    linkOhsModules,
    linkOhsModulesWithRefs,
    linkUpstreamOhs,
    moduleSlotWidth,
    ohsCandidatePaths,
    packOhsModule,
    remapDecl,
    verifyLinkedUpstreams,
 )
import DHCoreHost.Mutate (mutate)
import DHCoreHost.OHS (
    DeclKey (..),
    GlobalKey (..),
    ModuleName,
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsGlobalImport (..),
    OhsModule (..),
    OhsSlotRef (..),
    OhsStats (..),
    OhsStatus (..),
    computeDeclAbiHashes,
    declEntryHash,
    declEntryKey,
    decodeOhs,
    encodeOhs,
    inspectOhsBytes,
    ohsVersion,
    readOhsFile,
    stampOhsAbiHashes,
    validateOhsTarget,
    zeroFingerprint,
 )
import DHCoreHost.Prim (int8Lit, intLit, word64Lit, wordLit)
import DHCoreHost.Surface (parseSurfaceFileBytes, surfaceFileBytesToOhs, surfaceFileToOhs)
import DHCoreHost.SurfaceDhs (renderOhsToDhs)
import DHCoreHost.SurfaceHs (emitHaskellFile)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as LBS
import Data.Functor.Identity (Identity (..))
import Data.IntMap.Strict qualified as IntMap
import Data.List (find, isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Set qualified as Set
import System.Environment (getArgs)
import System.Exit (exitFailure)

n0, n1, n2 :: Nat
n0 = Zero
n1 = Succ Zero
n2 = Succ (Succ Zero)

uFlag :: Ty
uFlag = TTm (EMatch Unmatchable)

expect :: Bool -> String -> IO ()
expect True _ = pure ()
expect False msg = putStrLn ("FAIL: " ++ msg) >> exitFailure

expectLeft :: Either String a -> String -> IO ()
expectLeft (Left _) _ = pure ()
expectLeft (Right _) msg = putStrLn ("FAIL (expected Left): " ++ msg) >> exitFailure

-- | Expect a failure whose message contains @needle@.
expectLeftWith :: String -> Either String a -> String -> IO ()
expectLeftWith needle (Left err) msg =
    unless (needle `isInfixOf` err) $
        putStrLn ("FAIL (" ++ msg ++ "): expected '" ++ needle ++ "', got: " ++ err) >> exitFailure
expectLeftWith _ (Right _) msg = putStrLn ("FAIL (expected Left): " ++ msg) >> exitFailure

expectRight :: Either String a -> String -> IO a
expectRight (Right x) _ = pure x
expectRight (Left err) msg = putStrLn ("FAIL (" ++ msg ++ "): " ++ err) >> exitFailure

-- | Construct a named binding placeholder before stamping ABI hashes.
mkBind :: ModuleName -> String -> OhsStatus -> Maybe Ty -> Maybe Expr -> OhsBinding
mkBind modName name st mTy mBody =
    OhsBinding
        { ohbName = name
        , ohbKey = GKBinding modName name
        , ohbStatus = st
        , ohbType = mTy
        , ohbBody = mBody
        , ohbReason = ""
        , ohbValAbiHash = zeroFingerprint
        , ohbEqAbiHash = Nothing
        }

-- | Construct a 'DeclDef' placeholder before stamping ABI hashes.
mkDef :: DeclKey -> Decl -> OhsDeclEntry
mkDef dk d = DeclDef dk d zeroFingerprint

-- | Look up a declaration's stamped ABI hash in an upstream module.
declImportFrom :: OhsModule -> DeclKey -> IO OhsDeclEntry
declImportFrom m dk = case find (\e -> declEntryKey e == dk) (ohsDecls m) of
    Just e -> pure (DeclImport dk (declEntryHash e))
    Nothing -> putStrLn ("FAIL: decl " ++ show dk ++ " not found in " ++ ohsModuleName m) >> exitFailure

-- | Look up a binding slot's stamped ABI hash in an upstream module.
globalImportFrom :: OhsModule -> String -> OhsSlotRef -> IO OhsGlobalImport
globalImportFrom m name sr =
    let gk = GKBinding (ohsModuleName m) name
     in case find (\b -> ohbKey b == gk) (ohsBindings m) of
            Nothing -> putStrLn ("FAIL: binding " ++ name ++ " not found in " ++ ohsModuleName m) >> exitFailure
            Just b -> case sr of
                SlotVal -> pure (OhsGlobalImport gk SlotVal (ohbValAbiHash b))
                SlotEq -> case ohbEqAbiHash b of
                    Just h -> pure (OhsGlobalImport gk SlotEq h)
                    Nothing -> putStrLn ("FAIL: binding " ++ name ++ " has no eq ABI hash in " ++ ohsModuleName m) >> exitFailure

-- | Stamp a synthetic module with canonical per-item ABI hashes.
mkMod ::
    ModuleName ->
    [ModuleName] ->
    [OhsDeclEntry] ->
    [OhsGlobalImport] ->
    [OhsBinding] ->
    IO OhsModule
mkMod name imps decls globImps binds =
    expectRight
        ( stampOhsAbiHashes
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = Nothing
                , ohsModuleName = name
                , ohsOptLevel = 0
                , ohsSafeMode = "None"
                , ohsImportModules = imps
                , ohsDecls = decls
                , ohsGlobalImports = globImps
                , ohsBindings = binds
                , ohsKernelChecked = False
                }
        )
        ("stamp " ++ name)

-- | Test 1: Non-prefix named declaration remapping and cross-module evaluation.
testNonPrefixRemap :: IO ()
testNonPrefixRemap = do
    let natKey = DKTyCon "UpNonPrefix" "Nat" []
        tagKey = DKTyCon "UpNonPrefix" "Tag" []
        boolKey = DKTyCon "DownNonPrefix" "Bool" []
        natDeclAt d = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon d)]]
        tagDeclAt dNat = MkDecl [kVal (TCon dNat)] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        -- Up: decls = [Nat (0), Tag (1)]
        upNat = TCon n0
        upZ = ECon n0 n0 [] [] [] [] []
        upS x = ECon n0 n1 [] [TagTm] [] [] [x]
        upSuccFn = ELam ModeP TMultMany upNat (upS (EVar n0))
    upMod <-
        mkMod
            "UpNonPrefix"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [ mkBind "UpNonPrefix" "zeroVal" OhsVerified (Just upNat) (Just upZ)
            , mkBind "UpNonPrefix" "succVal" OhsVerified (Just (tArrLifted ModeP uFlag TMultMany upNat upNat)) (Just upSuccFn)
            ]
    impNat <- declImportFrom upMod natKey
    impTag <- declImportFrom upMod tagKey
    impZero <- globalImportFrom upMod "zeroVal" SlotVal
    impSucc <- globalImportFrom upMod "succVal" SlotVal
    -- Down: decls = [Bool (0), import Nat (1), import Tag (2)] (shifted relative to Up!)
    -- Global imports: level 0 = zeroVal, level 1 = succVal -> EVar 0 = succVal, EVar 1 = zeroVal.
    let downNat = TCon n1
        downOne = EApp (EVar n0) (EVar n1)
        downTrue = ECon n0 n1 [] [] [] [] []
    downMod <-
        mkMod
            "DownNonPrefix"
            ["UpNonPrefix"]
            [mkDef boolKey boolDecl, impNat, impTag]
            [impZero, impSucc]
            [ mkBind "DownNonPrefix" "oneVal" OhsVerified (Just downNat) (Just downOne)
            , mkBind "DownNonPrefix" "trueVal" OhsVerified (Just (TCon n0)) (Just downTrue)
            ]
    (linked, _) <- expectRight (checkLinkedOhs True True False [upMod] downMod) "non-prefix remap check"
    expect (length (loSig linked) == 3) "merged signature should deduplicate Nat and Tag to 3 decls"
    case lmBindings (loTarget linked) of
        oneBind : _ -> case (ohbType oneBind, ohbBody oneBind) of
            (Just ty, Just expr) -> do
                envUp <- expectRight (verifyLinkedUpstreams True True False linked) "non-prefix upstream verify"
                let val = evalInCheckedEnv envUp ty expr
                expect
                    (val == Just (show (upS upZ)))
                    ("unexpected evaluation of oneVal: " ++ show val)
            _ -> expect False "missing oneVal type/body"
        [] -> expect False "missing target bindings in non-prefix test"
    putStrLn "PASS TestOhsLink: non-prefix named declaration remapping and cross-module evaluation"

-- | Test 2: Structural twins (Bool vs Switch) stay distinct by DeclKey.
testStructuralTwins :: IO ()
testStructuralTwins = do
    let boolKey = DKTyCon "UpBool" "Bool" []
        switchKey = DKTyCon "DownSwitch" "Switch" []
        famKey = DKTyCon "DownSwitch" "F" []
        enumDecl = MkDecl [] [MkCon [], MkCon []]
    upMod <-
        mkMod
            "UpBool"
            []
            [mkDef boolKey enumDecl]
            []
            [mkBind "UpBool" "bTrue" OhsVerified (Just (TCon n0)) (Just (ECon n0 n1 [] [] [] [] []))]
    impBool <- declImportFrom upMod boolKey
    impBTrue <- globalImportFrom upMod "bTrue" SlotVal
    let famDecl =
            MkFamilyDecl
                [kType]
                OpenEquations
                [ MkFamilyRule [] [Constructor n0 []] (TCon n0)
                , MkFamilyRule [] [Constructor n1 []] (TCon n1)
                ]
    downMod <-
        mkMod
            "DownSwitch"
            ["UpBool"]
            [impBool, mkDef switchKey enumDecl, mkDef famKey famDecl]
            [impBTrue]
            [ mkBind
                "DownSwitch"
                "switchToBool"
                OhsVerified
                (Just (tArrLifted ModeP uFlag TMultMany (TCon n1) (TCon n0)))
                (Just (ELam ModeP TMultMany (TCon n1) (EVar n1)))
            ]
    (linked, _) <- expectRight (checkLinkedOhs True False False [upMod] downMod) "structural twins check"
    expect (length (loSig linked) == 3) "Bool, Switch, and open family F must remain 3 distinct declarations"
    putStrLn "PASS TestOhsLink: structural twin datatypes remain distinct"

-- | A linked promoted pattern follows the datatype index and keeps the constructor tag.
testPromotedFamilyRemap :: IO ()
testPromotedFamilyRemap = do
    let prefixKey = DKTyCon "PromotedUp" "Prefix" []
        boolKey = DKTyCon "PromotedUp" "Bool" []
        familyKey = DKTyCon "PromotedDown" "Pick" []
        enumDecl = MkDecl [] [MkCon [], MkCon []]
        pickDecl d =
            MkFamilyDecl
                [kVal (TCon d)]
                ClosedEquations
                [ MkFamilyRule [] [Promoted d n1 [] []] (TCon d)
                , MkFamilyRule [] [Promoted d n0 [] []] (TCon d)
                ]
    up <- mkMod "PromotedUp" [] [mkDef prefixKey enumDecl, mkDef boolKey enumDecl] [] []
    impBool <- declImportFrom up boolKey
    down <- mkMod "PromotedDown" ["PromotedUp"] [impBool, mkDef familyKey (pickDecl n0)] [] []
    downBytes <- expectRight (encodeOhs down) "encode promoted pattern module"
    decoded <- expectRight (decodeOhs downBytes) "promoted pattern round trip"
    (linked, _) <- expectRight (checkLinkedOhs True False False [up] decoded) "linked promoted family"
    expect (loSig linked == [enumDecl, enumDecl, pickDecl n1]) "promoted pattern must remap the datatype and keep both tags"
    putStrLn "PASS TestOhsLink: promoted family patterns preserve declaration and constructor identity"

-- | Test 3: Transparent upstream binding unfolds across a module boundary via SlotEq.
testTransparentCrossModule :: IO ()
testTransparentCrossModule = do
    let natKey = DKTyCon "UpTrans" "Nat" []
        tagKey = DKTyCon "UpTrans" "Tag" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        tagDecl = MkDecl [kVal (TCon n0)] [MkCon []]
        natTy = TCon n0
        tagTy i = tConApp n1 [i]
        zeroE = ECon n0 n0 [] [] [] [] []
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
    upMod <-
        mkMod
            "UpTrans"
            []
            [mkDef natKey natDecl, mkDef tagKey tagDecl]
            []
            [mkBind "UpTrans" "zDef" OhsTransparent (Just natTy) (Just zeroE)]
    impNat <- declImportFrom upMod natKey
    impTag <- declImportFrom upMod tagKey
    impZVal <- globalImportFrom upMod "zDef" SlotVal
    impZEq <- globalImportFrom upMod "zDef" SlotEq
    -- Level 0 = zDef (SlotVal -> TVar 1), Level 1 = zDef (SlotEq -> CoVar 0 :: TVar 1 ~ 'Z).
    downMod <-
        mkMod
            "DownTrans"
            ["UpTrans"]
            [impNat, impTag]
            [impZVal, impZEq]
            [ mkBind
                "DownTrans"
                "useUpTransparent"
                OhsVerified
                (Just (tagTy (TVar n1)))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)])))
            ]
    (linked, _) <- expectRight (checkLinkedOhs True True False [upMod] downMod) "transparent cross-module check"
    envUp <- expectRight (verifyLinkedUpstreams True True False linked) "transparent upstream verify"
    case lmBindings (loTarget linked) of
        b : _ -> case (ohbType b, ohbBody b) of
            (Just ty, Just expr) -> do
                let val = evalInCheckedEnv envUp ty expr
                expect (val == Just (show mkTagZ)) ("unexpected transparent eval: " ++ show val)
                case mutate expr of
                    Just bad ->
                        case inferInCheckedEnv envUp bad of
                            Just a | a == ty -> expect False "kernel accepted mutated transparent cast"
                            _ -> pure ()
                    Nothing -> expect False "expected useUpTransparent to be mutable"
            _ -> expect False "missing transparent target binding"
        [] -> expect False "missing target bindings in transparent test"
    putStrLn "PASS TestOhsLink: transparent upstream unfolding and cross-module mutation rejection"

{- | Test 4: Diamond module graph, reordered deps, bundled non-.ohs decl
deduplication across diamond arms, and conflicting bundled decl rejection.
-}
testDiamondAndBundledDecls :: IO ()
testDiamondAndBundledDecls = do
    let natKey = DKTyCon "ModA" "Nat" []
        -- Non-.ohs bundled library declaration duplicated in ModB, ModC, and ModD.
        bundledBoolKey = DKTyCon "GHC.Internal.Types" "Bool" []
        pairKey = DKTyCon "ModD" "Pair" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        badBoolDecl = MkDecl [] [MkCon [], MkCon [], MkCon []]
        pairDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar n1), SField TMultMany (TVar n1)]]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
    modA <-
        mkMod
            "ModA"
            []
            [mkDef natKey natDecl]
            []
            [mkBind "ModA" "baseNat" OhsVerified (Just natTy) (Just zE)]
    impNat <- declImportFrom modA natKey
    impBase <- globalImportFrom modA "baseNat" SlotVal
    -- ModB bundles GHC.Internal.Types.Bool as DeclDef.
    modB <-
        mkMod
            "ModB"
            ["ModA"]
            [impNat, mkDef bundledBoolKey boolDecl]
            [impBase]
            [ mkBind
                "ModB"
                "flagB"
                OhsVerified
                (Just (TCon n1))
                (Just (EApp (ELam ModeP TMultMany natTy (ECon n1 n1 [] [] [] [] [])) (EVar n0)))
            ]
    -- ModC also bundles GHC.Internal.Types.Bool as an identical DeclDef.
    modC <-
        mkMod
            "ModC"
            ["ModA"]
            [impNat, mkDef bundledBoolKey boolDecl]
            [impBase]
            [mkBind "ModC" "numC" OhsVerified (Just natTy) (Just (sE (EVar n0)))]
    -- ModCConflict bundles GHC.Internal.Types.Bool with a conflicting 3-constructor body.
    modCConflict <-
        mkMod
            "ModC"
            ["ModA"]
            [impNat, mkDef bundledBoolKey badBoolDecl]
            [impBase]
            [mkBind "ModC" "numC" OhsVerified (Just natTy) (Just (sE (EVar n0)))]
    impFlagB <- globalImportFrom modB "flagB" SlotVal
    impNumC <- globalImportFrom modC "numC" SlotVal
    let pairTy = tConApp n2 [TCon n1, natTy]
    -- ModD imports [flagB (lvl 0 -> idx 1), numC (lvl 1 -> idx 0)] and also bundles Bool.
    modD <-
        mkMod
            "ModD"
            ["ModA", "ModB", "ModC"]
            [impNat, mkDef bundledBoolKey boolDecl, mkDef pairKey pairDecl]
            [impFlagB, impNumC]
            [ mkBind
                "ModD"
                "pairBC"
                OhsVerified
                (Just pairTy)
                (Just (ECon n2 n0 [TCon n1, natTy] [TagTm, TagTm] [] [] [EVar n1, EVar n0]))
            ]
    -- Order 1: [ModA, ModB, ModC] -> ModD
    (linked1, _) <- expectRight (checkLinkedOhs True True False [modA, modB, modC] modD) "diamond order A,B,C"
    expect (length (loSig linked1) == 3) "bundled GHC.Internal.Types.Bool must deduplicate to 3 total decls (Nat, Bool, Pair)"
    -- Order 2: [ModA, ModC, ModB] -> ModD (reordered independent upstreams!)
    (linked2, _) <- expectRight (checkLinkedOhs True True False [modA, modC, modB] modD) "diamond reordered A,C,B"
    expect (length (loSig linked2) == 3) "reordered diamond must still have 3 deduplicated decls"
    -- Conflicting bundled declaration must be rejected!
    expectLeftWith
        "conflicting declaration"
        (linkOhsModules [modA, modB, modCConflict] modD)
        "conflicting bundled Bool definition across diamond arms must fail"
    -- Missing dependency must fail!
    expectLeft (linkOhsModules [modA, modB] modD) "missing ModC must fail"
    -- Duplicate module name must fail!
    expectLeft (linkOhsModules [modA, modA] modB) "duplicate ModA must fail"
    putStrLn "PASS TestOhsLink: diamond re-indexing, bundled non-.ohs decl dedup, and conflict rejection"

{- | Test 5: Per-item ABI stability under reordering, unrelated additions,
opaque body edits, transparent body edits (SlotEq vs SlotVal), advisory fields,
and 3-module chain propagation.
-}
testAbiStability :: IO ()
testAbiStability = do
    let natKey = DKTyCon "UpStable" "Nat" []
        tagKey = DKTyCon "UpStable" "Tag" []
        extraKey = DKTyCon "UpStable" "Extra" []
        boolKey = DKTyCon "UpStable" "Bool" []
        natDeclAt d = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon d)]]
        tagDeclAt d = MkDecl [kVal (TCon d)] [MkCon []]
        enumDecl = MkDecl [] [MkCon [], MkCon []]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
        rowA = mkBind "UpStable" "a" OhsVerified (Just natTy) (Just zE)
        rowB = mkBind "UpStable" "b" OhsVerified (Just natTy) (Just (sE zE))
        rowT = mkBind "UpStable" "tVal" OhsTransparent (Just natTy) (Just zE)
    upBase <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [rowA, rowB, rowT]
    impNat <- declImportFrom upBase natKey
    impTag <- declImportFrom upBase tagKey
    impBVal <- globalImportFrom upBase "b" SlotVal
    impTVal <- globalImportFrom upBase "tVal" SlotVal
    impTEq <- globalImportFrom upBase "tVal" SlotEq
    -- DownValOnly uses UpStable.b (SlotVal) and UpStable.tVal (SlotVal ONLY, no SlotEq!).
    -- Virtual base: lvl 0 = b (idx 1), lvl 1 = tVal (idx 0).
    downValOnly <-
        mkMod
            "DownValOnly"
            ["UpStable"]
            [impNat]
            [impBVal, impTVal]
            [ mkBind "DownValOnly" "c" OhsVerified (Just natTy) (Just (sE (EVar n1)))
            , mkBind "DownValOnly" "useTAsVal" OhsVerified (Just natTy) (Just (sE (EVar n1)))
            ]
    -- DownEqConsumer uses UpStable.tVal's unfolding equality (SlotVal + SlotEq).
    let proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
        tagTy i = tConApp n1 [i]
    downEqConsumer <-
        mkMod
            "DownEqConsumer"
            ["UpStable"]
            [impNat, impTag]
            [impTVal, impTEq]
            [ mkBind
                "DownEqConsumer"
                "useTEq"
                OhsVerified
                (Just (tagTy (TVar n1)))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n0)])))
            ]
    impUseTEq <- globalImportFrom downEqConsumer "useTEq" SlotVal
    topChain <-
        mkMod
            "TopChain"
            ["UpStable", "DownEqConsumer"]
            [impNat, impTag]
            [impTVal, impUseTEq]
            [mkBind "TopChain" "reexportUseTEq" OhsVerified (Just (tagTy (TVar n1))) (Just (EVar n0))]

    let evalFirst :: String -> OhsModule -> OhsModule -> IO (Maybe String)
        evalFirst label upM downM = do
            linked <- expectRight (linkOhsModules [upM] downM) (label ++ ": link")
            envUp <- expectRight (verifyLinkedUpstreams True True False linked) (label ++ ": verify upstreams")
            case lmBindings (loTarget linked) of
                b : _ | Just ty <- ohbType b, Just e <- ohbBody b -> pure (evalInCheckedEnv envUp ty e)
                _ -> expect False (label ++ ": missing first binding") >> pure Nothing

    -- Baseline: DownValOnly.c = S UpStable.b = S (S Z).
    v0 <- evalFirst "baseline" upBase downValOnly
    expect (v0 == Just (show (sE (sE zE)))) ("baseline DownValOnly.c must be S (S Z), got " ++ show v0)
    _ <- expectRight (checkLinkedOhs False False False [upBase] downEqConsumer) "baseline DownEqConsumer"
    _ <- expectRight (checkLinkedOhs False False False [upBase, downEqConsumer] topChain) "baseline TopChain"

    -- 1. Reordering/swapping two upstream bindings of the same type (a and b):
    --    DownValOnly STILL links and STILL refers to UpStable.b (S (S Z)), NOT a!
    upSwapped <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [rowB, rowA, rowT]
    vSwapped <- evalFirst "swapped" upSwapped downValOnly
    expect (vSwapped == Just (show (sE (sE zE)))) ("after swapping a and b, DownValOnly.c must stay S (S Z), got " ++ show vSwapped)

    -- 2. Adding an unrelated datatype (Extra at index 0, shifting Nat/Tag!) and unrelated binding:
    let shiftedNat = TCon n1
        shiftedZ = ECon n1 n0 [] [] [] [] []
        shiftedS x = ECon n1 n1 [] [TagTm] [] [] [x]
    upWithExtra <-
        mkMod
            "UpStable"
            []
            [mkDef extraKey enumDecl, mkDef natKey (natDeclAt n1), mkDef tagKey (tagDeclAt n1)]
            []
            [ mkBind "UpStable" "unrelated" OhsVerified (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] []))
            , mkBind "UpStable" "a" OhsVerified (Just shiftedNat) (Just shiftedZ)
            , mkBind "UpStable" "b" OhsVerified (Just shiftedNat) (Just (shiftedS shiftedZ))
            , mkBind "UpStable" "tVal" OhsTransparent (Just shiftedNat) (Just shiftedZ)
            ]
    (linkedExtra, _) <- expectRight (checkLinkedOhs True True False [upWithExtra] downValOnly) "unrelated decl + binding in Up"
    envUpExtra <- expectRight (verifyLinkedUpstreams True True False linkedExtra) "verify upWithExtra"
    case lmBindings (loTarget linkedExtra) of
        b : _
            | Just ty <- ohbType b
            , Just e <- ohbBody b ->
                expect (evalInCheckedEnv envUpExtra ty e == Just (show (shiftedS (shiftedS shiftedZ)))) "DownValOnly.c after unrelated additions must be S (S Z)"
        _ -> expect False "missing binding after unrelated additions"
    _ <- expectRight (checkLinkedOhs False False False [upWithExtra] downEqConsumer) "DownEqConsumer unaffected by unrelated additions"

    -- 3. Editing an opaque (OhsVerified) body of the same type (b = S (S Z)):
    --    valAbiHash is unchanged -> DownValOnly links without re-exporting and evaluates to S (S (S Z))!
    upEditedOpaque <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [ rowA
            , mkBind "UpStable" "b" OhsVerified (Just natTy) (Just (sE (sE zE)))
            , rowT
            ]
    vOpaque <- evalFirst "edited opaque" upEditedOpaque downValOnly
    expect (vOpaque == Just (show (sE (sE (sE zE))))) ("after editing opaque b to 2, DownValOnly.c must be S (S (S Z)), got " ++ show vOpaque)
    -- Tampering an opaque body to an ill-typed term (with ohsKernelChecked = True) STILL fails kernel checking!
    upTamperedOpaque0 <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0), mkDef boolKey enumDecl]
            []
            [ rowA
            , mkBind "UpStable" "b" OhsVerified (Just natTy) (Just (ECon n2 n0 [] [] [] [] []))
            , rowT
            ]
    let upTamperedOpaque = upTamperedOpaque0{ohsKernelChecked = True}
    expectLeftWith
        "verification failed in UpStable"
        (checkLinkedOhs False False False [upTamperedOpaque] downValOnly)
        "tampered opaque body with checked=True must fail kernel check"

    -- 4. Editing a transparent (OhsTransparent) body (tVal = S Z):
    --    SlotEq consumer FAILS with ABI hash mismatch; SlotVal-only consumer SUCCEEDS!
    upEditedTrans <-
        mkMod
            "UpStable"
            []
            [mkDef natKey (natDeclAt n0), mkDef tagKey (tagDeclAt n0)]
            []
            [ rowA
            , rowB
            , mkBind "UpStable" "tVal" OhsTransparent (Just natTy) (Just (sE zE))
            ]
    expectLeftWith
        "ABI hash mismatch"
        (linkOhsModules [upEditedTrans] downEqConsumer)
        "editing transparent body must fail SlotEq consumer"
    expectLeftWith
        "ABI hash mismatch"
        (linkOhsModules [upEditedTrans, downEqConsumer] topChain)
        "editing transparent body must fail 3-module chain"
    (linkedValOnly, _) <- expectRight (checkLinkedOhs True True False [upEditedTrans] downValOnly) "editing transparent body must succeed for SlotVal-only consumer"
    envUpT <- expectRight (verifyLinkedUpstreams True True False linkedValOnly) "verify upEditedTrans"
    case lmBindings (loTarget linkedValOnly) of
        [_, useTBind]
            | Just ty <- ohbType useTBind
            , Just e <- ohbBody useTBind ->
                expect (evalInCheckedEnv envUpT ty e == Just (show (sE (sE zE)))) "SlotVal-only consumer must evaluate S (S Z)"
        _ -> expect False "missing useTAsVal binding"

    -- Advisory fields do not affect ABI hashes.
    let upAdvisory =
            upBase
                { ohsKernelChecked = True
                , ohsOptLevel = 2
                , ohsSafeMode = "Safe"
                , ohsBindings = [r{ohbReason = "advisory"} | r <- ohsBindings upBase]
                }
    _ <- expectRight (checkLinkedOhs False False False [upAdvisory] downEqConsumer) "advisory fields must not break linking"
    putStrLn "PASS TestOhsLink: per-item ABI stability (swap, unrelated add, opaque edit, transparent SlotEq vs SlotVal, chain)"

-- | Test 6: Disk ABI hash tamper rejection and kernel tamper rejection with checked=True.
testSyntheticTamper :: IO ()
testSyntheticTamper = do
    let natKey = DKTyCon "UpTamper" "Nat" []
        boolKey = DKTyCon "UpTamper" "Bool" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        badDecl = MkDecl [] [MkCon [], MkCon [], MkCon []]
    upGood <-
        mkMod
            "UpTamper"
            []
            [mkDef natKey natDecl, mkDef boolKey boolDecl]
            []
            [ mkBind "UpTamper" "v" OhsVerified (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] []))
            , mkBind "UpTamper" "t" OhsTransparent (Just (TCon n0)) (Just (ECon n0 n0 [] [] [] [] []))
            ]
    impNat <- declImportFrom upGood natKey
    impBool <- declImportFrom upGood boolKey
    impV <- globalImportFrom upGood "v" SlotVal
    downGood <-
        mkMod
            "DownTamper"
            ["UpTamper"]
            [impNat, impBool]
            [impV]
            [mkBind "DownTamper" "useV" OhsVerified (Just (TCon n0)) (Just (EVar n0))]
    -- Corrupt a DeclDef on disk without updating its stored ABI hash -> linkOhsModules rejects!
    let upBadDiskDecl =
            upGood
                { ohsDecls = case ohsDecls upGood of
                    [d0, DeclDef k _ h] -> [d0, DeclDef k badDecl h]
                    ds -> ds
                }
    expectLeftWith "ABI hash mismatch" (linkOhsModules [upBadDiskDecl] downGood) "corrupted DeclDef disk hash must fail"
    -- Corrupt an OhsTransparent body on disk without updating ohbEqAbiHash -> linkOhsModules rejects!
    let upBadDiskTrans =
            upGood
                { ohsBindings = case ohsBindings upGood of
                    [bv, bt] -> [bv, bt{ohbBody = Just (ECon n1 n0 [] [] [] [] [])}]
                    bs -> bs
                }
    expectLeftWith "ABI hash mismatch" (linkOhsModules [upBadDiskTrans] downGood) "corrupted transparent body disk hash must fail"
    -- Tamper downstream OhsVerified body with ohsKernelChecked = True -> kernel rejects!
    let downBad =
            downGood
                { ohsBindings = case ohsBindings downGood of
                    b : bs -> b{ohbBody = Just (ECon n1 n0 [] [] [] [] [])} : bs
                    [] -> []
                , ohsKernelChecked = True
                }
    expectLeftWith "verification failed in DownTamper" (checkLinkedOhs False False False [upGood] downBad) "tampered downstream with checked=True must fail"
    putStrLn "PASS TestOhsLink: disk ABI hash tamper rejection and kernel tamper rejection"

-- | Test 7: Reject earlier headers and round-trip representative syntax in the current format.
testOldFormat :: IO ()
testOldFormat = do
    emptyMod <- mkMod "OldFormat" [] [] [] []
    bytes <- expectRight (encodeOhs emptyMod) "encode OldFormat"
    let
        -- Bytes 4 to 7 hold the format version (big endian), after the magic.
        withVer w = LBS.take 4 bytes <> LBS.pack [0, 0, 0, w] <> LBS.drop 8 bytes
    expectLeftWith "re-export" (decodeOhs (withVer 1)) "format-1 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 3)) "format-3 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 4)) "format-4 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 5)) "format-5 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 6)) "format-6 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 7)) "format-7 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 8)) "format-8 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 9)) "format-9 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 10)) "format-10 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 11)) "format-11 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 12)) "format-12 artifact must be rejected with a re-export hint"
    expectLeftWith "re-export" (decodeOhs (withVer 13)) "format-13 artifact must be rejected with a re-export hint"
    expectLeftWith "unsupported .ohs version 20" (decodeOhs (withVer 20)) "format-20 artifact must be rejected with a version error"
    let unitModName = "FixedUnit"
        unitTy = TArr ModeP uFlag TMultMany typeHeadLifted (TTypeHead SortType (primRepTy PUnit)) TMatchability (TPrim PUnit)
        unitExpr = ELam ModeP TMultMany TMatchability (ELit LUnit)
        unitRow = mkBind unitModName "unit" OhsVerified (Just unitTy) (Just unitExpr)
    unitMod <- mkMod unitModName [] [] [] [unitRow]
    unitBytes <- expectRight (encodeOhs unitMod) "encode UnitFormat"
    let staleUnit = LBS.take 4 unitBytes <> LBS.pack [0, 0, 0, 13] <> LBS.drop 8 unitBytes
    expectLeftWith "unsupported .ohs version 13" (decodeOhs staleUnit) "reject the actual unit payload under a stale header"
    unitRt <- expectRight (decodeOhs unitBytes) "decode the fixed-unit primitive tags"
    _ <- expectRight (checkLinkedOhs True False True [] unitRt) "check the decoded fixed-unit binding"
    unitDhs <- expectRight (renderOhsToDhs Nothing unitRt) "render a fixed-unit binding"
    unitParsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) unitDhs))) "parse the fixed-unit binding"
    _ <- expectRight (surfaceFileToOhs unitModName "" unitParsed) "elaborate the printed fixed-unit binding"
    -- Roundtrip test for v9 nodes (TMultiplicity/TMultOne/TMultMany/TMultMul,
    -- EMultOne/EMultMany/EMultMul, CoMultMul/CoSelMult/CoSelMultR, SubMultCo/ESubMult),
    -- plus v8 CoLam/CoLamR/CoTLam/CoCoLam/CoFix/CoLet/CoAbsurd,
    -- v7 KCo/CoKindDom/CoAllD/RCoAllD/TCast/CoGReflFun, and v6 KCoFun/TCApp/CoCApp/CoCoArr.
    let kCo = KCoFun TMatchability TMatchability kType
        tyCApp = TAll ModeP uFlag kCo (TCApp (TVar n0) (CoRefl TMatchability))
        coCAppExpr =
            ETLam
                ModeP
                kCo
                ( ELam
                    ModeP
                    TMultMany
                    (TCApp (TVar n0) (CoRefl TMatchability))
                    (ECast (EVar n0) (CoCApp (CoRefl (TVar n1)) (CoRefl TMatchability) (CoRefl TMatchability)))
                )
        tyCoArr = TCoArr kType kType TMatchability TMatchability TMatchability
        coCoArrExpr =
            ELam
                ModeP
                TMultMany
                tyCoArr
                (ECast (EVar n0) (CoCoArr (CoRefl TMatchability) (CoRefl TMatchability) (CoRefl TMatchability)))
        kFun = KFun (TTm (EMatch Matchable)) (kVal TMatchability) kType
        kcoFun =
            KCoTrans
                (KCoFunK (CoRefl (TTm (EMatch Matchable))) (KCoTy (CoRefl TMatchability)) (KCoRefl kType))
                (KCoSym (KCoRefl kFun))
        kcoCo = KCoCoFun (CoRefl TMatchability) (CoRefl TMatchability) (KCoRefl kType)
        tyAllIdx = TAll ModeP uFlag (kVal TMatchability) TMatchability
        kcoAllDom = KCoAllDom (RCoRefl tyAllIdx)
        coAllDExpr =
            ELam
                ModeP
                TMultMany
                (TAll ModeP uFlag kFun TMatchability)
                (ECast (EVar n0) (CoAllD ModeP (CoRefl uFlag) kcoFun (CoRefl TMatchability)))
        rcoAllDExpr =
            ELam
                ModeP
                TMultMany
                (TAll ModeP uFlag kCo TMatchability)
                (ECastR (EVar n0) (RCoAllD ModeP (CoRefl uFlag) kcoCo (RCoRefl TMatchability)))
        kindDomExpr =
            ELam
                ModeP
                TMultMany
                TMatchability
                (ECast (EVar n0) (CoKindDom kcoAllDom))
        greflFunExpr =
            ETLam
                ModeP
                kFun
                ( ELam
                    ModeP
                    TMultMany
                    (TApp (TVar n0) (TTm (EMatch Matchable)))
                    (ECast (EVar n0) (CoApp (CoGReflFun (TVar n1) kcoFun) (CoRefl (TTm (EMatch Matchable)))))
                )
        tyGReflFun =
            TAll
                ModeP
                uFlag
                kFun
                ( tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TApp (TVar n0) (TTm (EMatch Matchable)))
                    (TApp (TCast (TVar n0) kcoFun) (TTm (EMatch Matchable)))
                )
        -- v8 expression congruence coercions observed via CoCoArr.
        wrapCong kL kR lhsE rhsE co =
            ( tArrLifted ModeP uFlag TMultMany (TCoArr kL kType (TTm lhsE) TMatchability TMatchability) (TCoArr kR kType (TTm rhsE) TMatchability TMatchability)
            , ELam
                ModeP
                TMultMany
                (TCoArr kL kType (TTm lhsE) TMatchability TMatchability)
                (ECast (EVar n0) (CoCoArr co (CoRefl TMatchability) (CoRefl TMatchability)))
            )
        (tyCoLam, coLamExpr) =
            let k = kVal (tArrLifted ModeP uFlag TMultMany TMatchability TMatchability)
             in wrapCong
                    k
                    k
                    (ELam ModeP TMultMany TMatchability (EVar n0))
                    (ELam ModeP TMultMany TMatchability (adjustLamBody (CoRefl TMatchability) (EVar n0)))
                    (CoLam ModeP TMultMany (CoRefl TMatchability) (CoRefl (TVar n0)))
        (tyCoLamR, coLamRExpr) =
            wrapCong
                (kVal (TPi ModeP Specified TMultMany TMatchability TMatchability))
                (kVal (TPi ModeP Inferred TMultMany TMatchability TMatchability))
                (ELamR ModeP Specified TMultMany TMatchability (EVar n0))
                (ELamR ModeP Inferred TMultMany TMatchability (adjustLamBody (CoRefl TMatchability) (EVar n0)))
                (CoLamR ModeP Specified Inferred TMultMany (CoRefl TMatchability) (CoRefl (TVar n0)))
        (tyCoTLam, coTLamExpr) =
            let k = kVal (TAll ModeP uFlag kType (tArrLifted ModeP uFlag TMultMany (TVar n0) (TVar n0)))
             in wrapCong
                    k
                    k
                    (ETLam ModeP kType (ELam ModeP TMultMany (TVar n0) (EVar n0)))
                    (ETLam ModeP kType (adjustTLamBody kType (KCoRefl kType) (ELam ModeP TMultMany (TVar n0) (EVar n0))))
                    (CoTLam ModeP (KCoRefl kType) (CoRefl (TTm (ELam ModeP TMultMany (TVar n0) (EVar n0)))))
        (tyCoCoLam, coCoLamExpr) =
            let k = kVal (TCoArr kType (kVal TMatchability) TMatchability (TTm (EMatch Matchable)) TMatchability)
             in wrapCong
                    k
                    k
                    (ECoLam TMatchability (TTm (EMatch Matchable)) (EMatch Matchable))
                    (ECoLam TMatchability (TTm (EMatch Matchable)) (adjustCoLamBody (CoRefl TMatchability) (CoRefl (TTm (EMatch Matchable))) (EMatch Matchable)))
                    (CoCoLam (CoRefl TMatchability) (CoRefl (TTm (EMatch Matchable))) (CoRefl (TTm (EMatch Matchable))))
        (tyCoFix, coFixExpr) =
            wrapCong
                (kVal TMatchability)
                (kVal TMatchability)
                (EFix TMatchability (EVar n0))
                (EFix TMatchability (adjustFixBody (CoRefl TMatchability) (EVar n0)))
                (CoFix (CoRefl TMatchability) (CoRefl (TVar n0)))
        (tyCoLet, coLetExpr) =
            wrapCong
                (kVal TMatchability)
                (kVal TMatchability)
                (ELet TMultMany TMatchability (EMatch Matchable) (EVar n0))
                (ELet TMultMany TMatchability (EMatch Matchable) (adjustLamBody (CoRefl TMatchability) (EVar n0)))
                (CoLet TMultMany (CoRefl TMatchability) (CoRefl (TTm (EMatch Matchable))) (CoRefl (TVar n0)))
        tyCoAbsurd =
            TCoArr
                (kVal TMatchability)
                (kVal TMatchability)
                (TTm (EMatch Matchable))
                (TTm (EMatch Unmatchable))
                ( tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TCoArr (kVal TMatchability) kType (TTm (EAbsurd TMatchability (CoVar n0))) TMatchability TMatchability)
                    (TCoArr (kVal TMatchability) kType (TTm (EAbsurd TMatchability (CoVar n0))) TMatchability TMatchability)
                )
        coAbsurdExpr =
            ECoLam
                (TTm (EMatch Matchable))
                (TTm (EMatch Unmatchable))
                ( ELam
                    ModeP
                    TMultMany
                    (TCoArr (kVal TMatchability) kType (TTm (EAbsurd TMatchability (CoVar n0))) TMatchability TMatchability)
                    (ECast (EVar n0) (CoCoArr (CoAbsurd (CoRefl TMatchability) (CoVar n1) (CoVar n1)) (CoRefl TMatchability) (CoRefl TMatchability)))
                )
        -- v9 graded multiplicity and directed sub-multiplicity nodes.
        mArr1 = tArrLifted ModeP uFlag TMultOne TMatchability TMatchability
        mArrW = tArrLifted ModeP uFlag TMultMany TMatchability TMatchability
        smOne = SMCoOne ModeP uFlag TMultMany typeHeadLifted typeHeadLifted TMatchability TMatchability
        tySubMultOne = tArrLifted ModeP uFlag TMultMany mArr1 mArrW
        subMultOneExpr = ELam ModeP TMultMany mArr1 (ESubMult (EVar n0) (SMCoTrans (SMCoRefl mArr1) smOne))
        tySubMultArr =
            tArrLifted
                ModeP
                uFlag
                TMultMany
                (tArrLifted ModeP uFlag TMultOne mArrW mArr1)
                (tArrLifted ModeP uFlag TMultOne mArr1 mArrW)
        subMultArrExpr =
            ELam
                ModeP
                TMultMany
                (tArrLifted ModeP uFlag TMultOne mArrW mArr1)
                (ESubMult (EVar n0) (SMCoArr ModeP uFlag TMultOne typeHeadLifted typeHeadLifted smOne smOne))
        tySubMultAll =
            tArrLifted
                ModeP
                uFlag
                TMultMany
                (TAll ModeP uFlag kType (tArrLifted ModeP uFlag TMultOne (TVar n0) (TVar n0)))
                (TAll ModeP uFlag kType (tArrLifted ModeP uFlag TMultMany (TVar n0) (TVar n0)))
        subMultAllExpr =
            ELam
                ModeP
                TMultMany
                (TAll ModeP uFlag kType (tArrLifted ModeP uFlag TMultOne (TVar n0) (TVar n0)))
                (ESubMult (EVar n0) (SMCoAll ModeP uFlag kType (SMCoOne ModeP uFlag TMultMany typeHeadLifted typeHeadLifted (TVar n0) (TVar n0))))
        tySubMultPi =
            tArrLifted
                ModeP
                uFlag
                TMultMany
                (TPi ModeP Specified TMultMany TMatchability mArr1)
                (TPi ModeP Specified TMultMany TMatchability mArrW)
        subMultPiExpr =
            ELam
                ModeP
                TMultMany
                (TPi ModeP Specified TMultMany TMatchability mArr1)
                (ESubMult (EVar n0) (SMCoPi ModeP Specified TMultMany TMatchability smOne))
        tyMultMulEq = TCoArr (kVal TMultiplicity) (kVal TMultiplicity) (TMultMul TMultOne TMultMany) (TMultMul TMultOne TMultMany) TMatchability
        tyCoMultMul = tArrLifted ModeP uFlag TMultMany tyMultMulEq tyMultMulEq
        coMultMulExpr =
            ELam
                ModeP
                TMultMany
                tyMultMulEq
                (ECast (EVar n0) (CoCoArr (CoMultMul (CoRefl TMultOne) (CoRefl TMultMany)) (CoRefl (TMultMul TMultOne TMultMany)) (CoRefl TMatchability)))
        tyMultOneEq = TCoArr (kVal TMultiplicity) (kVal TMultiplicity) TMultOne TMultOne TMatchability
        tyCoSelMult = TCoArr kType kType mArr1 mArr1 (tArrLifted ModeP uFlag TMultMany tyMultOneEq tyMultOneEq)
        coSelMultExpr =
            ECoLam
                mArr1
                mArr1
                ( ELam
                    ModeP
                    TMultMany
                    tyMultOneEq
                    (ECast (EVar n0) (CoCoArr (CoSelMult (CoVar n1)) (CoRefl TMultOne) (CoRefl TMatchability)))
                )
        tyCoSelMultR = TCoArrR mArr1 mArr1 (tArrLifted ModeP uFlag TMultMany tyMultOneEq tyMultOneEq)
        coSelMultRExpr =
            ECoLamR
                mArr1
                mArr1
                ( ELam
                    ModeP
                    TMultMany
                    tyMultOneEq
                    (ECast (EVar n0) (CoCoArr (CoSelMultR (RCoVar n1)) (CoRefl TMultOne) (CoRefl TMatchability)))
                )
    v9Mod <-
        mkMod
            "V9Nodes"
            []
            []
            []
            [ mkBind "V9Nodes" "cappId" OhsVerified (Just (TAll ModeP uFlag kCo (tArrLifted ModeP uFlag TMultMany (TCApp (TVar n0) (CoRefl TMatchability)) (TCApp (TVar n0) (CoRefl TMatchability))))) (Just coCAppExpr)
            , mkBind "V9Nodes" "coArrId" OhsVerified (Just (tArrLifted ModeP uFlag TMultMany tyCoArr tyCoArr)) (Just coCoArrExpr)
            , mkBind "V9Nodes" "allDId" OhsVerified (Just (tArrLifted ModeP uFlag TMultMany (TAll ModeP uFlag kFun TMatchability) (TAll ModeP uFlag kFun TMatchability))) (Just coAllDExpr)
            , mkBind "V9Nodes" "rallDId" OhsVerified (Just (tArrLifted ModeP uFlag TMultMany (TAll ModeP uFlag kCo TMatchability) (TAll ModeP uFlag kCo TMatchability))) (Just rcoAllDExpr)
            , mkBind "V9Nodes" "kindDomId" OhsVerified (Just (tArrLifted ModeP uFlag TMultMany TMatchability TMatchability)) (Just kindDomExpr)
            , mkBind "V9Nodes" "greflFunId" OhsVerified (Just tyGReflFun) (Just greflFunExpr)
            , mkBind "V9Nodes" "coLamId" OhsVerified (Just tyCoLam) (Just coLamExpr)
            , mkBind "V9Nodes" "coLamRId" OhsVerified (Just tyCoLamR) (Just coLamRExpr)
            , mkBind "V9Nodes" "coTLamId" OhsVerified (Just tyCoTLam) (Just coTLamExpr)
            , mkBind "V9Nodes" "coCoLamId" OhsVerified (Just tyCoCoLam) (Just coCoLamExpr)
            , mkBind "V9Nodes" "coFixId" OhsVerified (Just tyCoFix) (Just coFixExpr)
            , mkBind "V9Nodes" "coLetId" OhsVerified (Just tyCoLet) (Just coLetExpr)
            , mkBind "V9Nodes" "coAbsurdId" OhsVerified (Just tyCoAbsurd) (Just coAbsurdExpr)
            , mkBind "V9Nodes" "multOneVal" OhsVerified (Just TMultiplicity) (Just EMultOne)
            , mkBind "V9Nodes" "multManyVal" OhsVerified (Just TMultiplicity) (Just EMultMany)
            , mkBind "V9Nodes" "multMulVal" OhsVerified (Just TMultiplicity) (Just (EMultMul EMultOne EMultMany))
            , mkBind "V9Nodes" "subMultOneId" OhsVerified (Just tySubMultOne) (Just subMultOneExpr)
            , mkBind "V9Nodes" "subMultArrId" OhsVerified (Just tySubMultArr) (Just subMultArrExpr)
            , mkBind "V9Nodes" "subMultAllId" OhsVerified (Just tySubMultAll) (Just subMultAllExpr)
            , mkBind "V9Nodes" "subMultPiId" OhsVerified (Just tySubMultPi) (Just subMultPiExpr)
            , mkBind "V9Nodes" "coMultMulId" OhsVerified (Just tyCoMultMul) (Just coMultMulExpr)
            , mkBind "V9Nodes" "coSelMultId" OhsVerified (Just tyCoSelMult) (Just coSelMultExpr)
            , mkBind "V9Nodes" "coSelMultRId" OhsVerified (Just tyCoSelMultR) (Just coSelMultRExpr)
            ]
    v9Bytes <- expectRight (encodeOhs v9Mod) "encode v9Mod"
    v9Rt <- expectRight (decodeOhs v9Bytes) "v9 round-trip decode"
    expect (v9Rt == v9Mod && tyCApp == tyCApp) "v9 round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v9Rt) "v9 kernel check"
    v9Dhs <- expectRight (renderOhsToDhs Nothing v9Rt) "v9 renderOhsToDhs"
    v9Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v9Dhs))) "v9 parseSurfaceFileBytes"
    v9FromDhs <- expectRight (surfaceFileToOhs "V9Nodes" "" v9Parsed) "v9 surfaceFileToOhs"
    _ <- expectRight (checkLinkedOhs True True False [] v9FromDhs) "v9 lossless .ohs <-> .dhs kernel check"
    -- Roundtrip test for v10 nodes (TermMode ModeL, MkCoDecl, SSizeOrd, TSize/TExtSize,
    -- TSize0/TSizeUp/TSizeMax/TSizeFin/TSizeInfty, TSizeLt/TSizeLe/TDelayed/TSizeArr,
    -- ESizeOrdLam/EDelay/EForce/ECoerceSize/SubDelay).
    let snatDecl =
            MkDecl
                [kVal TSize]
                [ MkCon []
                , MkCon [SEx (kVal TSize), SSizeOrd SizeLt SortSize (TVar n0) (TVar n1), SField TMultMany (TApp (TCon n0) (TVar n1))]
                ]
        coboxDecl = MkCoDecl [kVal TSize, kType] [MkCon [SField TMultMany (TVar n0)]]
        tyLogId = tArrLifted ModeL uFlag TMultMany TMatchability TMatchability
        logIdExpr = ELam ModeL TMultMany TMatchability (EVar n0)
        tySubDelay =
            TAll
                ModeP
                uFlag
                (kVal TSize)
                ( TAll
                    ModeP
                    uFlag
                    (kVal TSize)
                    ( TSizeArr
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( tArrLifted
                            ModeP
                            uFlag
                            TMultMany
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n1) (TCon n0))
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n0) (TCon n0))
                        )
                    )
                )
        subDelayExpr =
            ETLam
                ModeP
                (kVal TSize)
                ( ETLam
                    ModeP
                    (kVal TSize)
                    ( ESizeOrdLam
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( ELam
                            ModeP
                            TMultMany
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n2) (TCon n0))
                            ( ECoerceSize
                                (EVar n0)
                                ( SubDelay
                                    SortSize
                                    (TVar (Succ n2))
                                    (TVar n2)
                                    (TCon n0)
                                    (TCon n0)
                                    (SOrdVar n1)
                                    (SubRefl (TApp (TCon n0) (TVar n1)))
                                )
                            )
                        )
                    )
                )
    v10Mod <-
        mkMod
            "V10Nodes"
            []
            [ mkDef (DKTyCon "V10Nodes" "SNat" []) snatDecl
            , mkDef (DKTyCon "V10Nodes" "CoBox" []) coboxDecl
            ]
            []
            [ mkBind "V10Nodes" "logId" OhsVerified (Just tyLogId) (Just logIdExpr)
            , mkBind "V10Nodes" "subDelay" OhsVerified (Just tySubDelay) (Just subDelayExpr)
            ]
    v10Bytes <- expectRight (encodeOhs v10Mod) "encode v10Mod"
    v10Rt <- expectRight (decodeOhs v10Bytes) "v10 round-trip decode"
    expect (v10Rt == v10Mod) "v10 round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v10Rt) "v10 kernel check"
    -- SubDelay binds 2 variables in its pointwise subtyping proof (m and ev).
    -- With SNat2 :: Size -> Size -> Type, the outer size binder i is TVar 5 inside
    -- SubDelay's body (depth 4 + 2 = 6). At buggy depth 4, localAssumptions would
    -- falsely blame outer1@2 (5 - 4 = 1), and Link's traverseVarsSizeSubEv would
    -- shift TVar 5 as if it were an upstream slot.
    let n3 = Succ n2
        n5 = Succ (Succ n3)
        n6 = Succ n5
        snat2Decl = MkDecl [kVal TSize, kVal TSize] [MkCon []]
        tySubDelay2 =
            TAll
                ModeP
                uFlag
                (kVal TSize)
                ( TAll
                    ModeP
                    uFlag
                    (kVal TSize)
                    ( TSizeArr
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( tArrLifted
                            ModeP
                            uFlag
                            TMultMany
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n1) (TApp (TCon n0) (TVar n1)))
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n0) (TApp (TCon n0) (TVar n1)))
                        )
                    )
                )
        subDelay2Expr =
            ETLam
                ModeP
                (kVal TSize)
                ( ETLam
                    ModeP
                    (kVal TSize)
                    ( ESizeOrdLam
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( ELam
                            ModeP
                            TMultMany
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n2) (TApp (TCon n0) (TVar n2)))
                            ( ECoerceSize
                                (EVar n0)
                                ( SubDelay
                                    SortSize
                                    (TVar n3)
                                    (TVar n2)
                                    (TApp (TCon n0) (TVar n3))
                                    (TApp (TCon n0) (TVar n3))
                                    (SOrdVar n1)
                                    (SubRefl (TApp (TApp (TCon n0) (TVar n5)) (TVar n1)))
                                )
                            )
                        )
                    )
                )
        outerPast = [Set.singleton ("outer0", 1), Set.singleton ("outer1", 2)]
        subDelayAssumpFalse = localAssumptions tySubDelay2 (Just subDelay2Expr) outerPast
    expect
        (Set.null subDelayAssumpFalse)
        ("SubDelay must not blame outer assumed slots for bound variable i (TVar 5), got " ++ show subDelayAssumpFalse)
    let subDelayUsingOuter =
            ETLam
                ModeP
                (kVal TSize)
                ( ETLam
                    ModeP
                    (kVal TSize)
                    ( ESizeOrdLam
                        (TSizeLe SortSize (TVar n0) (TVar n1))
                        ( ELam
                            ModeP
                            TMultMany
                            (TDelayed SortSize (TTm (EMatch Matchable)) (TVar n2) (TApp (TCon n0) (TVar n2)))
                            ( ECoerceSize
                                (EVar n0)
                                ( SubDelay
                                    SortSize
                                    (TVar n3)
                                    (TVar n2)
                                    (TApp (TCon n0) (TVar n3))
                                    (TApp (TCon n0) (TVar n3))
                                    (SOrdVar n1)
                                    (SubRefl (TApp (TApp (TCon n0) (TVar n6)) (TVar n1)))
                                )
                            )
                        )
                    )
                )
        subDelayAssumpTrue = localAssumptions tySubDelay2 (Just subDelayUsingOuter) outerPast
    expect
        (subDelayAssumpTrue == Set.singleton ("outer0", 1))
        ("SubDelay must report outer0@1 referenced at depth 4 + 2 = 6, got " ++ show subDelayAssumpTrue)
    upPadMod <-
        mkMod
            "V10Pad"
            []
            [ mkDef (DKTyCon "V10Pad" "SNat2" []) snat2Decl
            , mkDef (DKTyCon "V10Pad" "Pad" []) (MkDecl [] [MkCon []])
            ]
            []
            [ mkBind "V10Pad" "pad0" OhsVerified (Just (TCon n1)) (Just (ECon n1 0 [] [] [] [] []))
            , mkBind "V10Pad" "pad1" OhsVerified (Just (TCon n1)) (Just (ECon n1 0 [] [] [] [] []))
            ]
    impSNat2 <- declImportFrom upPadMod (DKTyCon "V10Pad" "SNat2" [])
    impPadDecl <- declImportFrom upPadMod (DKTyCon "V10Pad" "Pad" [])
    impPad1 <- globalImportFrom upPadMod "pad1" SlotVal
    v10WithUp <-
        mkMod
            "V10WithUp"
            ["V10Pad"]
            [impSNat2, impPadDecl]
            [impPad1]
            [ mkBind "V10WithUp" "subDelayUp" OhsVerified (Just tySubDelay2) (Just subDelay2Expr)
            ]
    _ <- expectRight (checkLinkedOhs True True False [upPadMod] v10WithUp) "v10 SubDelay cross-module link check"
    v10Dhs <- expectRight (renderOhsToDhs Nothing v10Rt) "v10 renderOhsToDhs"
    v10Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v10Dhs))) "v10 parseSurfaceFileBytes"
    v10FromDhs <- expectRight (surfaceFileToOhs "V10Nodes" "" v10Parsed) "v10 surfaceFileToOhs"
    _ <- expectRight (checkLinkedOhs True True False [] v10FromDhs) "v10 lossless .ohs <-> .dhs kernel check"
    let modName = "V11Nodes"
        decls = [mkDef (DKTyCon modName "Equality" []) (MkDecl [] [MkCon []])]
        funTy = tArrLifted ModeP uFlag TMultMany TMatchability TMatchability
        castBody co = ELam ModeP TMultMany TMatchability (ECast (EVar n0) co)
        node = CoFunExt n0 TMatchability (TCon n0) (EVar n0)
        binding name co = mkBind modName name OhsVerified (Just funTy) (Just (castBody co))
    ordinary <- mkMod modName [] decls [] [binding "transport" (CoRefl TMatchability)]
    _ <- expectRight (checkLinkedOhs True False False [] ordinary) "ordinary cast control"
    v11Mod <- mkMod modName [] decls [] [binding "transport" node]
    let claimedChecked = v11Mod{ohsKernelChecked = True}
    v11Bytes <- expectRight (encodeOhs claimedChecked) "encode claimedChecked"
    v11Rt <- expectRight (decodeOhs v11Bytes) "raw function extensionality round-trip"
    expect (v11Rt == claimedChecked) "round-trip must preserve all coercion fields"
    expectLeftWith "verification failed in V11Nodes" (checkLinkedOhs True False False [] v11Rt) "function extensionality must remain untypable after decoding"
    v11Dhs <- expectRight (renderOhsToDhs Nothing v11Rt) "render raw function extensionality"
    v11Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v11Dhs))) "parse raw function extensionality"
    expectLeftWith "definition body failed kernel type check" (surfaceFileToOhs modName "" v11Parsed) "surface function extensionality must remain untypable"

    let allowed f g p = isJust (devoidDec [True] (CoFunExt n0 f g p))
        value = EMatch Unmatchable
        maskedType = TTm (ECast value (CoVar n0))
        underBinder index = ECoLam TMatchability TMatchability (ECast value (CoVar index))
    expect (not (allowed maskedType TMatchability value)) "function extensionality must inspect its left endpoint"
    expect (not (allowed TMatchability maskedType value)) "function extensionality must inspect its right endpoint"
    expect (not (allowed TMatchability TMatchability (ECastR value (RCoVar n0)))) "function extensionality must inspect representational evidence in its proof"
    expect (allowed TMatchability TMatchability (underBinder n0)) "a newly bound coercion variable is outside the mask"
    expect (not (allowed TMatchability TMatchability (underBinder n1))) "the outer masked variable stays forbidden under a binder"
    putStrLn "PASS TestOhsLink: old .ohs formats rejected and function extensionality preserved as untypable syntax"

-- | Recheck machine addition after decoding. Reject width and literal mutations.
testIntAddTarget :: IO ()
testIntAddTarget = do
    let mod64 = "Native64"
        mod32 = "Native32"
        scalar p = TArr ModeP uFlag TMultMany typeHeadLifted (TTypeHead SortType (primRepTy p)) TMatchability (TPrim p)
        constant = ELam ModeP TMultMany TMatchability
        lit = ELit . intLit
        binding m p e = mkBind m "computed" OhsVerified (Just (scalar p)) (Just (constant e))
        at w m p e = do
            artifact <- mkMod m [] [] [] [binding m p e]
            pure artifact{ohsTargetWidth = Just w}
    native64 <- at Int64Bits mod64 PInt (EIntAdd Int64Bits (lit 1) (lit 2))
    native32 <- at Int32Bits mod32 PInt (EIntAdd Int32Bits (lit 1) (lit 2))
    encoded <- expectRight (encodeOhs native64) "encode native64"
    let withWidthTag width = LBS.take 8 encoded <> LBS.singleton width <> LBS.drop 9 encoded
    decoded <- expectRight (decodeOhs encoded) "decode width-stamped addition"
    expect (decoded == native64) "round-trip retains the exact target and node width"
    _ <- expectRight (checkLinkedOhs True False False [] decoded) "check decoded addition"
    expectLeftWith "invalid .ohs target-width byte" (decodeOhs (withWidthTag 31)) "reject unknown target width"
    expectLeftWith "IntAdd width disagrees" (decodeOhs (withWidthTag 32)) "reject wrong node width in the wire decoder"
    expectLeftWith "IntAdd width disagrees" (decodeOhs (withWidthTag 0)) "reject addition in a portable artifact"
    expectLeftWith "IntAdd width disagrees" (linkOhsModules [] native64{ohsTargetWidth = Just Int32Bits}) "reject wrong node width during direct linking"
    expectLeftWith "mixed .ohs target widths" (linkOhsModules [native32] native64) "reject mixed machine targets"
    portable <- mkMod "Portable" [] [] [] []
    _ <- expectRight (linkOhsModules [portable] native64) "link portable literals alongside native arithmetic"
    largeInt <- at Int32Bits mod32 PInt (lit (2 ^ (31 :: Int)))
    largeWord <- at Int32Bits mod32 PWord (ELit (wordLit (2 ^ (32 :: Int))))
    largeKey <- at Int32Bits mod32 PInt (ECaseLit (lit 0) (TPrim PInt) [intLit (2 ^ (31 :: Int))] [lit 1] (lit 0))
    largeIntBytes <- expectRight (encodeOhs largeInt) "encode largeInt"
    largeWordBytes <- expectRight (encodeOhs largeWord) "encode largeWord"
    largeKeyBytes <- expectRight (encodeOhs largeKey) "encode largeKey"
    expectLeftWith "Int# literal outside .ohs target range" (decodeOhs largeIntBytes) "reject outside-range Int# literal"
    expectLeftWith "Word# literal outside .ohs target range" (decodeOhs largeWordBytes) "reject outside-range Word# literal"
    expectLeftWith "Int# literal outside .ohs target range" (decodeOhs largeKeyBytes) "reject outside-range literal case key"
    let fromSurface artifact = do
            dhs <- renderOhsToDhs Nothing artifact
            parsed <- parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) dhs))
            surfaceFileToOhs "WideSurface" "" parsed
    wideSurface <- expectRight (fromSurface largeInt{ohsTargetWidth = Just Int64Bits}) "surface retains a valid 64-bit literal"
    expect (ohsTargetWidth wideSurface == Just Int64Bits) "surface records a required 64-bit literal range"
    _ <- expectRight (checkLinkedOhs True False False [] wideSurface) "recheck the 64-bit surface artifact"
    tooLarge <- at Int64Bits mod64 PInt (lit (2 ^ (63 :: Int)))
    expectLeftWith "Int# literal outside .ohs target range" (fromSurface tooLarge) "surface rejects a literal outside both targets"
    putStrLn "PASS TestOhsLink: machine addition, native target widths, and literal range checks"

{- | Reparse the same strict primitive-result binder used by the computed
Seq cache, and keep the wire target and transparent equation ABI.
-}
testIntAddSurface :: IO ()
testIntAddSurface = do
    let mdl = "MachineCache"
        result = TPrim PInt
        fuel = iterate Succ Zero !! 24
        arrow = TArr ModeP uFlag TMultMany typeHeadLifted (TTypeHead SortType (primRepTy PInt)) TMatchability result
        lit = ELit . intLit
        bytes = BS.pack . map (fromIntegral . fromEnum)
        render artifact = expectRight (renderOhsToDhs Nothing artifact) "render a target-stamped module"
        reparse text = surfaceFileBytesToOhs mdl "main" (bytes text)
        loop = EApp (EFix arrow (EVar n0)) (EMatch Matchable)
        applyClosed f = EApp f (EMatch Matchable)
        strictCache w left right =
            ELam ModeP TMultMany TMatchability (ECaseLit (EIntAdd w left right) result [] [] (EVar n0))
        opaque name ty body = mkBind mdl name OhsVerified (Just ty) (Just body)
    env <- expectRight (initCheckedEnv True True False []) "initialize the closed evaluator"
    let runWidth w digits bound = do
            let body = strictCache w (lit (bound - 1)) (lit 1)
                cache = mkBind mdl "computed" OhsTransparent (Just arrow) (Just body)
                left = opaque "leftDemand" arrow (strictCache w loop (lit 1))
                right = opaque "rightDemand" arrow (strictCache w (lit 1) loop)
                unused = ELet TMultMany arrow (strictCache w loop loop) (EMatch Matchable)
            original <- mkMod mdl [] [] [] [cache, left, right, opaque "discarded" TMatchability unused]
            let artifact = original{ohsTargetWidth = Just w}
            artBytes <- expectRight (encodeOhs artifact) "encode width-stamped kernel artifact"
            decoded <- expectRight (decodeOhs artBytes) "read the original width-stamped kernel artifact"
            source <- render decoded
            expect (("@target " ++ digits ++ ";") `isInfixOf` source) "print the target declaration"
            surface <- expectRight (reparse source) "reparse kernel addition with its target"
            expect (ohsTargetWidth surface == Just w) "reparse retains the exact machine width"
            expect (ohsBindings surface == ohsBindings decoded) "bindings, types, bodies, and slot ABIs round trip"
            _ <- expectRight (checkLinkedOhs True False False [] surface) "GHC-free replay of the surface closure"
            case map ohbBody (ohsBindings surface) of
                [Just finite, Just demandLeft, Just demandRight, Just discarded] -> do
                    let wrapped = intLit (negate bound)
                        checkCache = ECaseLit (applyClosed finite) TMatchability [wrapped] [EMatch Matchable] (EMatch Unmatchable)
                    expect (evalInCheckedEnv env TMatchability checkCache == Just (show (EMatch Matchable))) "observed cache wraps at its target width"
                    expect (evalRTerm fuel (eraseTerm (applyClosed finite)) == Just (eraseTerm (ELit wrapped))) "erased cache wraps at the same width"
                    expect (evalRTerm fuel (eraseTerm (applyClosed demandLeft)) == Nothing) "left operand stays strict"
                    expect (evalRTerm fuel (eraseTerm (applyClosed demandRight)) == Nothing) "right operand stays strict"
                    expect (evalInCheckedEnv env TMatchability discarded == Just (show (EMatch Matchable))) "discarded cache stays lazy"
                _ -> fail "replayed binding bodies changed"
    runWidth Int32Bits "32" (2 ^ (31 :: Int))
    runWidth Int64Bits "64" (2 ^ (63 :: Int))
    let portable = "def target :: Matchability = Matchable; def intAdd :: Matchability = target;"
    portableModule <- expectRight (reparse portable) "older portable identifiers remain legal"
    expect (ohsTargetWidth portableModule == Nothing) "portable module keeps its unconstrained target"
    targetOnly <- render portableModule{ohsTargetWidth = Just Int64Bits}
    targetModule <- expectRight (reparse targetOnly) "preserve a native target on a width-independent module"
    expect (ohsTargetWidth targetModule == Just Int64Bits) "keep the explicit width even with no machine literals"
    expect (ohsBindings targetModule == ohsBindings portableModule) "target stamp preserves representative value ABI"
    targetProgram <- expectRight (reparse (targetOnly ++ "main = intAdd;")) "preserve the target on a program with an entry"
    expect (ohsTargetWidth targetProgram == Just Int64Bits) "entry-program export keeps the target"
    let sumDef width = "def computed :: Int# = @intAdd " ++ width ++ " (lit int 1) (lit int 2);"
    expectLeftWith "IntAdd width disagrees" (reparse ("@target 32;" ++ sumDef "64")) "reject an operator at another width"
    expectLeftWith "expected machine width 32 or 64" (reparse ("@target 48;" ++ portable)) "reject an unknown target width"
    expectLeftWith "expected machine width 32 or 64" (reparse (sumDef "48")) "reject an unknown operator width"
    expectLeftWith
        "definition body failed kernel type check"
        (reparse "@target 64; def wrong :: Int# = @intAdd 64 Matchable (lit int 2);")
        "reject an operand of the wrong kernel type"
    parsed <- expectRight (parseSurfaceFileBytes (bytes targetOnly)) "parse native metadata for Haskell emission"
    guarded <- expectRight (emitHaskellFile mdl "main" parsed) "emit a target-only native module"
    expect ("WORD_SIZE_IN_BITS != 64" `isInfixOf` guarded) "preserve the target on width-independent Haskell code"
    bare <- expectRight (parseSurfaceFileBytes (bytes (sumDef "32"))) "parse a bare width-tagged addition"
    emitted <- expectRight (emitHaskellFile mdl "main" bare) "emit native IntAdd at its stated width"
    expect ("WORD_SIZE_IN_BITS != 32" `isInfixOf` emitted && "(+#)" `isInfixOf` emitted) "a bare addition selects the target guard and primitive"
    mixed <- expectRight (parseSurfaceFileBytes (bytes ("@target 64;" ++ sumDef "32"))) "parse contradictory widths"
    expectLeftWith "requires one machine width" (emitHaskellFile mdl "main" mixed) "reject conflicting Haskell target guards"
    putStrLn "PASS TestOhsLink: surface addition, target metadata, demand, overflow, and binding ABI"

{- | Test 8: Named .ohs ABI stability and cross-module reduction for a
transparent mutually recursive group (layout L1).

Checks that:
- A SlotEq consumer reduces @evenN (S (S Z)) ~ True@ across modules using
  the transparent group row ('GKGroup') and rejects a false reduction
  @evenN (S Z) ~ True@.
- Editing the group body changes the 'GKGroup' @eqAbiHash@, rejecting the
  SlotEq consumer with @ABI hash mismatch@.
- A SlotVal-only consumer records only @(evenN, SlotVal)@ and stays
  ABI-compatible without re-exporting when the group body changes.
-}
testTransparentGroupAbi :: IO ()
testTransparentGroupAbi = do
    let ix i = iterate Succ Zero !! i
        natKey = DKTyCon "UpEven" "Nat" []
        boolKey = DKTyCon "UpEven" "Bool" []
        grpDeclKey = DKGroup "UpEven" ["evenN", "oddN"]
        isTrueKey = DKTyCon "UpEven" "IsTrue" []
        natTy = TCon (ix 0)
        boolTy = TCon (ix 1)
        grpTy = TCon (ix 2)
        isTrue b = tConApp (ix 3) [b]
        arrTy = tArrLifted ModeP uFlag TMultMany natTy boolTy
        zeroE = ECon (ix 0) (ix 0) [] [] [] [] []
        succE e = ECon (ix 0) (ix 1) [] [TagTm] [] [] [e]
        boolE i = ECon (ix 1) (ix i) [] [] [] [] []
        trueTy = TPro (ix 1) (ix 1) [] []
        proj j t = ECase TMultMany t arrTy [ELam ModeP TMultMany arrTy (ELam ModeP TMultMany arrTy (EVar (ix (1 - j))))]
        member z other = ELam ModeP TMultMany natTy (ECase TMultMany (EVar (ix 0)) boolTy [z, ELam ModeP TMultMany natTy (EApp (proj other (EVar (ix 2))) (EVar (ix 0)))])
        fixOrig = EFix grpTy (ECon (ix 2) (ix 0) [] [TagTm, TagTm] [] [] [member (boolE 1) 1, member (boolE 0) 0])
        -- Edited group body with the same types (evenN Z = False, oddN Z = True).
        fixEdited = EFix grpTy (ECon (ix 2) (ix 0) [] [TagTm, TagTm] [] [] [member (boolE 0) 1, member (boolE 1) 0])
        sig :: Sig
        sig =
            [ MkDecl [] [MkCon [], MkCon [SField TMultMany natTy]]
            , MkDecl [] [MkCon [], MkCon []]
            , MkDecl [] [MkCon [SField TMultMany arrTy, SField TMultMany arrTy]]
            , MkDecl [kVal boolTy] [MkCon [SEq (kVal boolTy) (kVal boolTy) (MkEqn (TVar (ix 0)) trueTy)]]
            ]
        decls =
            [ mkDef natKey (sig !! 0)
            , mkDef boolKey (sig !! 1)
            , mkDef grpDeclKey (sig !! 2)
            , mkDef isTrueKey (sig !! 3)
            ]
        mkUp fixE =
            mkMod
                "UpEven"
                []
                decls
                []
                [ OhsBinding "evenN+oddN" (GKGroup "UpEven" ["evenN", "oddN"]) OhsTransparent (Just grpTy) (Just fixE) "" zeroFingerprint Nothing
                , mkBind "UpEven" "evenN" OhsTransparent (Just arrTy) (Just (proj 0 (EVar (ix 1))))
                , mkBind "UpEven" "oddN" OhsTransparent (Just arrTy) (Just (proj 1 (EVar (ix 3))))
                ]
    upOrig <- mkUp fixOrig
    upEdited <- mkUp fixEdited
    luOrig <- expectRight (linkUpstreamOhs [upOrig]) "link UpEven"
    let shiftArg e = case e of
            EVar i -> EVar (Succ i)
            ECon d i ts ord xs kos es -> ECon d i ts ord xs kos (map shiftArg es)
            _ -> e
        cong hTy inner outer h h' co =
            let w = ELamR ModeP Specified TMultMany hTy (inner (EVar n0))
             in [CoSym (CoStep (EApp w h) (outer h)), CoCall w [co], CoStep (EApp w h') (outer h')]
        stepsTo stop e
            | stop e = []
            | otherwise = case stepExpr (luSig luOrig) e of
                Just e' -> CoStep e e' : stepsTo stop e'
                Nothing -> error ("no step in testTransparentGroupAbi: " ++ show e)
        chainCos [] = error "empty coercion chain"
        chainCos [c] = c
        chainCos (c : cs) = CoTrans c (chainCos cs)
        -- In luOrig scope [oddN eq(0), oddN(1), evenN eq(2), evenN(3), g eq(4), g(5)]:
        unfoldEven arg stop =
            chainCos $
                cong arrTy (\x -> EApp x (shiftArg arg)) (`EApp` arg) (EVar (ix 3)) (proj 0 (EVar (ix 5))) (CoVar (ix 2))
                    ++ cong grpTy (\x -> EApp (proj 0 x) (shiftArg arg)) (\x -> EApp (proj 0 x) arg) (EVar (ix 5)) fixOrig (CoVar (ix 4))
                    ++ stepsTo stop (EApp (proj 0 fixOrig) arg)
        two = succE (succE zeroE)
        one = succE zeroE
        eqBindGood =
            mkBind
                "DownEvenEq"
                "evenTwo"
                OhsVerified
                (Just (isTrue (reflect (EApp (EVar (ix 3)) two))))
                (Just (ECon (ix 3) (ix 0) [reflect (EApp (EVar (ix 3)) two)] [TagCo] [] [RANom (unfoldEven two (== boolE 1))] []))
        eqBindBad =
            mkBind
                "DownEvenBad"
                "evenOneBad"
                OhsVerified
                (Just (isTrue (reflect (EApp (EVar (ix 3)) one))))
                (Just (ECon (ix 3) (ix 0) [reflect (EApp (EVar (ix 3)) one)] [TagCo] [] [RANom (unfoldEven one (== boolE 0))] []))
        valBind =
            mkBind
                "DownEvenVal"
                "callEven"
                OhsVerified
                (Just boolTy)
                (Just (EApp (EVar (ix 3)) zeroE))
    downEq <- expectRight (packOhsModule "DownEvenEq" 0 "None" False (Just luOrig) (luSig luOrig) (luDeclKeys luOrig) [eqBindGood]) "pack DownEvenEq"
    downBad <- expectRight (packOhsModule "DownEvenBad" 0 "None" False (Just luOrig) (luSig luOrig) (luDeclKeys luOrig) [eqBindBad]) "pack DownEvenBad"
    downVal <- expectRight (packOhsModule "DownEvenVal" 0 "None" False (Just luOrig) (luSig luOrig) (luDeclKeys luOrig) [valBind]) "pack DownEvenVal"
    -- SlotVal-only consumer prunes GKGroup and imports only (UpEven.evenN, SlotVal).
    expect
        (map (\gi -> (ogiKey gi, ogiSlot gi)) (ohsGlobalImports downVal) == [(GKBinding "UpEven" "evenN", SlotVal)])
        ("expected SlotVal-only global import for DownEvenVal, got " ++ show (ohsGlobalImports downVal))
    -- Valid cross-module reduction through transparent group checks; false reduction fails!
    (linkedEq, _) <- expectRight (checkLinkedOhs False False False [upOrig] downEq) "DownEvenEq must check against UpEven"
    grpBundle <- expectRight (bundleLinkedOhs True ["evenTwo"] linkedEq) "bundle transparent recursive group evenTwo"
    expect
        (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings grpBundle) == [("UpEven.evenN+oddN", OhsTransparent), ("UpEven.evenN", OhsTransparent), ("evenTwo", OhsVerified)])
        ("unexpected transparent group bundle bindings: " ++ show (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings grpBundle)))
    _ <- expectRight (checkLinkedOhs False False False [] grpBundle) "verify transparent recursive group bundle standalone"
    expectLeftWith "verification failed in DownEvenBad" (checkLinkedOhs False False False [upOrig] downBad) "false reduction evenN 1 ~ True must fail kernel check"
    -- Editing the transparent group body invalidates SlotEq consumer, keeps SlotVal-only consumer valid!
    expectLeftWith "ABI hash mismatch" (linkOhsModules [upEdited] downEq) "editing transparent group body must fail SlotEq consumer"
    (linkedVal, _) <- expectRight (checkLinkedOhs True True False [upEdited] downVal) "editing transparent group body must succeed for SlotVal-only consumer"
    envUpEd <- expectRight (verifyLinkedUpstreams True True False linkedVal) "verify edited UpEven"
    case lmBindings (loTarget linkedVal) of
        [b]
            | Just ty <- ohbType b
            , Just e <- ohbBody b ->
                expect (evalInCheckedEnv envUpEd ty e == Just (show (boolE 0))) "SlotVal-only consumer must evaluate edited evenN Z = False"
        _ -> expect False "missing DownEvenVal binding"
    putStrLn "PASS TestOhsLink: transparent recursive group (L1) cross-module reduction, false-reduction rejection, and SlotEq vs SlotVal ABI stability"

-- | Test 9: Search-path auto-discovery (-I / -i), hierarchical paths, dedup, ambiguity, cycles.
testSearchPathDiscovery :: IO ()
testSearchPathDiscovery = do
    let natKey m = DKTyCon m "Nat" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        natTy = TCon n0
        zE = ECon n0 n0 [] [] [] [] []
        sE x = ECon n0 n1 [] [TagTm] [] [] [x]
    -- Chain A -> B -> C (with hierarchical names Foo.Bar and Baz.Qux).
    modA <-
        mkMod
            "Foo.Bar"
            []
            [mkDef (natKey "Foo.Bar") natDecl]
            []
            [mkBind "Foo.Bar" "baseA" OhsVerified (Just natTy) (Just zE)]
    impNatA <- declImportFrom modA (natKey "Foo.Bar")
    impBaseA <- globalImportFrom modA "baseA" SlotVal
    modB <-
        mkMod
            "Baz.Qux"
            ["Foo.Bar"]
            [impNatA]
            [impBaseA]
            [mkBind "Baz.Qux" "stepB" OhsVerified (Just natTy) (Just (sE (EVar n0)))]
    impStepB <- globalImportFrom modB "stepB" SlotVal
    modC <-
        mkMod
            "TopMod"
            ["Foo.Bar", "Baz.Qux"]
            [impNatA]
            [impStepB]
            [mkBind "TopMod" "topC" OhsVerified (Just natTy) (Just (sE (EVar n0)))]

    -- Candidate path helper checks both <Mod.Name>.ohs and <Mod/Name>.ohs and deduplicates dirs.
    expect
        (ohsCandidatePaths ["d1/", "d1", "d2"] "Foo.Bar" == ["d1/Foo.Bar.ohs", "d1/Foo/Bar.ohs", "d2/Foo.Bar.ohs", "d2/Foo/Bar.ohs"])
        ("unexpected candidates for Foo.Bar: " ++ show (ohsCandidatePaths ["d1/", "d1", "d2"] "Foo.Bar"))
    expect
        (ohsCandidatePaths ["d1"] "Flat" == ["d1/Flat.ohs"])
        ("flat module name must not duplicate dotted/slashed candidate: " ++ show (ohsCandidatePaths ["d1"] "Flat"))

    encA <- expectRight (encodeOhs modA) "encode modA"
    encB <- expectRight (encodeOhs modB) "encode modB"
    encC <- expectRight (encodeOhs modC) "encode modC"
    let runMem files dirs deps mTgt =
            runIdentity (discoverOhsWith (\p -> Identity (Right (Map.lookup p files))) dirs deps mTgt)

    -- 1. Resolve A -> B -> C with dotted Foo.Bar.ohs in d1 and slashed Baz/Qux.ohs in d2!
    let fsGood =
            Map.fromList
                [ ("d1/Foo.Bar.ohs", encA)
                , ("d2/Baz/Qux.ohs", encB)
                ]
    ups1 <- expectRight (runMem fsGood ["d1", "d2"] [] (Just modC)) "discover A -> B -> C"
    expect (map ohsModuleName ups1 == ["Foo.Bar", "Baz.Qux"]) ("expected topological order [Foo.Bar, Baz.Qux], got " ++ show (map ohsModuleName ups1))
    _ <- expectRight (checkLinkedOhs True True False ups1 modC) "verify discovered A -> B -> C"

    -- 2. Discover transitive upstream roots from explicit --dep Baz/Qux.ohs alone (as in dhcore-export)!
    upsRoots <- expectRight (runMem fsGood ["d1"] ["d2/Baz/Qux.ohs"] Nothing) "discover transitive roots"
    expect (map ohsModuleName upsRoots == ["Foo.Bar", "Baz.Qux"]) ("expected roots order [Foo.Bar, Baz.Qux], got " ++ show (map ohsModuleName upsRoots))

    -- 3. Deduplicate against explicit --dep (explicit --dep takes precedence over -I copy) and sort out-of-order --dep!
    let fsWithOverride = Map.insert "explicit/Foo.Bar.ohs" encA fsGood
    upsDedup <- expectRight (runMem fsWithOverride ["d1", "d2"] ["d2/Baz/Qux.ohs", "explicit/Foo.Bar.ohs"] (Just modC)) "dedup explicit --dep"
    expect (map ohsModuleName upsDedup == ["Foo.Bar", "Baz.Qux"]) ("expected dedup topological order, got " ++ show (map ohsModuleName upsDedup))

    -- 4. Reject missing dependency.
    expectLeftWith
        "missing imported .ohs dependency: Foo.Bar"
        (runMem (Map.singleton "d2/Baz/Qux.ohs" encB) ["d1", "d2"] [] (Just modC))
        "missing Foo.Bar must fail"

    -- 5. Reject ambiguous dependency across two search dirs AND dotted+slashed in one dir.
    let fsAmbTwoDirs = Map.insert "d2/Foo/Bar.ohs" encA fsGood
        fsAmbOneDir = Map.insert "d1/Foo/Bar.ohs" encA fsGood
    expectLeftWith
        "ambiguous .ohs dependency for Foo.Bar"
        (runMem fsAmbTwoDirs ["d1", "d2"] [] (Just modC))
        "duplicate Foo.Bar across two dirs must fail"
    expectLeftWith
        "ambiguous .ohs dependency for Foo.Bar"
        (runMem fsAmbOneDir ["d1", "d2"] [] (Just modC))
        "dotted and slashed Foo.Bar in one dir must fail"

    -- 6. Reject module name mismatch inside discovered file.
    let fsWrongName = Map.fromList [("d1/Foo.Bar.ohs", encB), ("d2/Baz/Qux.ohs", encB)]
    expectLeftWith
        "module name mismatch"
        (runMem fsWrongName ["d1", "d2"] [] (Just modC))
        "mismatched module name in file must fail"

    -- 7. Reject cyclic dependencies (3-node cycle, self-cycle, and target back-edge cycle).
    cycA <- mkMod "CycA" ["CycB"] [] [] []
    cycB <- mkMod "CycB" ["CycC"] [] [] []
    cycC <- mkMod "CycC" ["CycA"] [] [] []
    cycSelf <- mkMod "CycSelf" ["CycSelf"] [] [] []
    cycTgt <- mkMod "CycTgt" ["CycMid"] [] [] []
    cycMid <- mkMod "CycMid" ["CycTgt"] [] [] []
    encCycA <- expectRight (encodeOhs cycA) "encode cycA"
    encCycB <- expectRight (encodeOhs cycB) "encode cycB"
    encCycC <- expectRight (encodeOhs cycC) "encode cycC"
    encCycSelf <- expectRight (encodeOhs cycSelf) "encode cycSelf"
    encCycMid <- expectRight (encodeOhs cycMid) "encode cycMid"
    let fsCyc =
            Map.fromList
                [ ("d/CycA.ohs", encCycA)
                , ("d/CycB.ohs", encCycB)
                , ("d/CycC.ohs", encCycC)
                , ("d/CycSelf.ohs", encCycSelf)
                , ("d/CycMid.ohs", encCycMid)
                , ("d/Top.ohs", encC)
                ]
    expectLeftWith
        "cyclic .ohs dependency: CycA -> CycB -> CycC -> CycA"
        (runMem fsCyc ["d"] ["d/CycA.ohs"] Nothing)
        "3-node cycle must fail"
    expectLeftWith
        "cyclic .ohs dependency: CycSelf -> CycSelf"
        (runMem fsCyc ["d"] ["d/CycSelf.ohs"] Nothing)
        "self-cycle must fail"
    expectLeftWith
        "cyclic .ohs dependency: CycTgt -> CycMid -> CycTgt"
        (runMem fsCyc ["d"] [] (Just cycTgt))
        "target back-edge cycle must fail"
    putStrLn "PASS TestOhsLink: -I/-i search-path discovery (chain, dotted/slashed, dedup, missing, ambiguous, mismatch, cycles)"

-- | Test 10: Standalone closed bundling and --entry tree-shaking (transparent SlotEq, OhsAssumed, tamper rejection).
testBundleAndTreeShake :: IO ()
testBundleAndTreeShake = do
    let ix i = iterate Succ Zero !! i
        natKey = DKTyCon "UpBundle" "Nat" []
        tagKey = DKTyCon "UpBundle" "Tag" []
        boolKey = DKTyCon "UpBundle" "Bool" []
        unusedKey = DKTyCon "UpBundle" "Unused" []
        localDeadKey = DKTyCon "DownBundle" "LocalDead" []
        natDecl = MkDecl [] [MkCon [], MkCon [SField TMultMany (TCon n0)]]
        tagDecl = MkDecl [kVal (TCon n0)] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        unitDecl = MkDecl [] [MkCon []]
        natTy = TCon n0
        tagTy i = tConApp n1 [i]
        boolTy = TCon n2
        zeroE = ECon n0 n0 [] [] [] [] []
        succE x = ECon n0 n1 [] [TagTm] [] [] [x]
        proZ = TPro n0 n0 [] []
        mkTagZ = ECon n1 n0 [proZ] [] [] [] []
    upMod <-
        mkMod
            "UpBundle"
            []
            [mkDef natKey natDecl, mkDef tagKey tagDecl, mkDef boolKey boolDecl, mkDef unusedKey unitDecl]
            []
            [ mkBind "UpBundle" "unusedBind" OhsVerified (Just (TCon (ix 3))) (Just (ECon (ix 3) n0 [] [] [] [] []))
            , mkBind "UpBundle" "zeroVal" OhsVerified (Just natTy) (Just zeroE)
            , mkBind "UpBundle" "zDef" OhsTransparent (Just natTy) (Just zeroE)
            , (mkBind "UpBundle" "opaqueVal" OhsAssumed (Just boolTy) Nothing){ohbReason = "unsafe"}
            , (mkBind "UpBundle" "skippedUp" OhsSkipped Nothing Nothing){ohbReason = "skipped upstream"}
            ]
    impNat <- declImportFrom upMod natKey
    impTag <- declImportFrom upMod tagKey
    impBool <- declImportFrom upMod boolKey
    impZero <- globalImportFrom upMod "zeroVal" SlotVal
    impZVal <- globalImportFrom upMod "zDef" SlotVal
    impZEq <- globalImportFrom upMod "zDef" SlotEq
    impOpaque <- globalImportFrom upMod "opaqueVal" SlotVal
    -- Virtual base W = 4: lvl 0 = zeroVal, lvl 1 = zDef (Val), lvl 2 = zDef (Eq), lvl 3 = opaqueVal.
    downMod <-
        mkMod
            "DownBundle"
            ["UpBundle"]
            [impNat, impTag, impBool, mkDef localDeadKey unitDecl]
            [impZero, impZVal, impZEq, impOpaque]
            [ mkBind "DownBundle" "deadTarget" OhsVerified (Just (TCon (ix 3))) (Just (ECon (ix 3) n0 [] [] [] [] []))
            , mkBind
                "DownBundle"
                "useTrans"
                OhsVerified
                (Just (tagTy (TVar (ix 3))))
                (Just (ECast mkTagZ (CoCon n1 [CoSym (CoVar n2)])))
            , mkBind "DownBundle" "useAssumed" OhsVerified (Just boolTy) (Just (EVar n2))
            , mkBind "DownBundle" "usePlain" OhsVerified (Just natTy) (Just (succE (EVar (ix 6))))
            , (mkBind "DownBundle" "skippedTarget" OhsSkipped Nothing Nothing){ohbReason = "skipped target"}
            ]
    (linked, _) <- expectRight (checkLinkedOhs True True True [upMod] downMod) "check before bundling"

    -- 1. Full closure bundle: closed .ohs, drops OhsSkipped, keeps all 5 decls and 8 bindings.
    fullBundle <- expectRight (bundleLinkedOhs True [] linked) "full bundle"
    expect (null (ohsImportModules fullBundle)) "bundle must have empty ohsImportModules"
    expect (null (ohsGlobalImports fullBundle)) "bundle must have empty ohsGlobalImports"
    expect (all (\case DeclDef{} -> True; DeclImport{} -> False; DeclRegistered{} -> False) (ohsDecls fullBundle)) "bundle must contain only DeclDef"
    expect (ohsKernelChecked fullBundle) "bundle must record ohsKernelChecked = True"
    expect (length (ohsDecls fullBundle) == 5) ("expected 5 decls in full bundle, got " ++ show (length (ohsDecls fullBundle)))
    expect (length (ohsBindings fullBundle) == 8) ("expected 8 non-skipped bindings in full bundle, got " ++ show (length (ohsBindings fullBundle)))
    fullBytes <- expectRight (encodeOhs fullBundle) "encode full bundle"
    fullRT <- expectRight (decodeOhs fullBytes) "full bundle round-trip"
    expect (fullRT == fullBundle) "full bundle round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True True [] fullBundle) "full bundle must verify standalone with zero deps"

    -- 2. Tree-shaken --entry useTrans: keeps ONLY Nat, Tag and UpBundle.zDef (OhsTransparent) + useTrans!
    transBundle <- expectRight (bundleLinkedOhs True ["useTrans"] linked) "tree-shake useTrans"
    transBundleQual <- expectRight (bundleLinkedOhs True ["DownBundle.useTrans"] linked) "tree-shake qualified DownBundle.useTrans"
    expect (transBundle == transBundleQual) "plain and qualified --entry must produce identical bundle"
    expect (length (ohsDecls transBundle) == 2) ("expected 2 decls for useTrans, got " ++ show (length (ohsDecls transBundle)))
    expect
        (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings transBundle) == [("UpBundle.zDef", OhsTransparent), ("useTrans", OhsVerified)])
        ("unexpected bindings in useTrans bundle: " ++ show (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings transBundle)))
    (linkedTB, _) <- expectRight (checkLinkedOhs True True False [] transBundle) "verify useTrans bundle standalone"
    envTB0 <- expectRight (initCheckedEnv True True False (loSig linkedTB)) "init env for useTrans bundle eval"
    case lmBindings (loTarget linkedTB) of
        [zBind, uBind]
            | Just zTy <- ohbType zBind
            , Just zE <- ohbBody zBind
            , Just uTy <- ohbType uBind
            , Just uE <- ohbBody uBind -> case checkAndExtendEnv envTB0 (ohbName zBind) OhsTransparent zTy zE of
                CheckPassed envTB1 _ _ ->
                    expect (evalInCheckedEnv envTB1 uTy uE == Just (show mkTagZ)) "useTrans bundle must evaluate to MkTag 'Z"
                _ -> expect False "failed to replay transparent binding in bundle"
        _ -> expect False "expected exactly 2 bindings in useTrans bundle"

    -- 3. Tamper rejection on standalone bundle:
    --    (a) un-stamped OhsTransparent body tamper fails disk eq ABI check;
    --    (b) re-stamped OhsTransparent body tamper (with checked=True) fails kernel check;
    --    (c) OhsVerified body tamper (with checked=True) fails kernel check!
    let tamperedTransDisk =
            transBundle
                { ohsBindings = case ohsBindings transBundle of
                    [zb, ub] -> [zb{ohbBody = Just (succE zeroE)}, ub]
                    bs -> bs
                }
    expectLeftWith "ABI hash mismatch" (linkOhsModules [] tamperedTransDisk) "un-stamped transparent bundle tamper must fail ABI check"
    tamperedTransRestamped <- expectRight (stampOhsAbiHashes tamperedTransDisk{ohsKernelChecked = True}) "restamp tampered transparent bundle"
    expectLeftWith "verification failed in DownBundle" (checkLinkedOhs False False False [] tamperedTransRestamped) "re-stamped transparent bundle tamper with checked=True must fail kernel check"
    let tamperedOpaque =
            transBundle
                { ohsBindings = case ohsBindings transBundle of
                    [zb, ub] -> [zb, ub{ohbBody = Just (ECon n0 n0 [] [] [] [] [])}]
                    bs -> bs
                , ohsKernelChecked = True
                }
    expectLeftWith "verification failed in DownBundle" (checkLinkedOhs False False False [] tamperedOpaque) "tampered opaque binding in bundle with checked=True must fail kernel check"

    -- 4. Tree-shaken --entry useAssumed preserves OhsAssumed status and [assumes: UpBundle.opaqueVal@1]!
    assumpBundle <- expectRight (bundleLinkedOhs True ["useAssumed"] linked) "tree-shake useAssumed"
    expect (length (ohsDecls assumpBundle) == 1) ("expected 1 decl (Bool) for useAssumed, got " ++ show (length (ohsDecls assumpBundle)))
    expect
        (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings assumpBundle) == [("UpBundle.opaqueVal", OhsAssumed), ("useAssumed", OhsVerified)])
        ("unexpected bindings in useAssumed bundle: " ++ show (map (\b -> (ohbName b, ohbStatus b)) (ohsBindings assumpBundle)))
    (linkedAB, _) <- expectRight (checkLinkedOhs False False True [] assumpBundle) "verify useAssumed bundle standalone"
    envAB0 <- expectRight (initCheckedEnv False False True (loSig linkedAB)) "init env for useAssumed assumptions"
    case lmBindings (loTarget linkedAB) of
        [aBind, uBind]
            | Just aTy <- ohbType aBind
            , Just uTy <- ohbType uBind
            , Just uE <- ohbBody uBind -> case extendAssumedInEnv envAB0 (ohbName aBind) aTy (ohbReason aBind) of
                CheckPassed envAB1 _ _ -> case checkAndExtendEnv envAB1 (ohbName uBind) OhsVerified uTy uE of
                    CheckPassed _ (Just roots) _ ->
                        expect (roots == Set.singleton ("UpBundle.opaqueVal", 1)) ("expected assumption UpBundle.opaqueVal@1, got " ++ show roots)
                    _ -> expect False "useAssumed in bundle failed check"
                _ -> expect False "assumed binding in bundle failed kind-check"
        _ -> expect False "expected 2 bindings in useAssumed bundle"

    -- 5. Tree-shaken --entry usePlain drops OhsAssumed and evaluates standalone with zero assumptions.
    plainBundle <- expectRight (bundleLinkedOhs True ["usePlain"] linked) "tree-shake usePlain"
    expect (length (ohsDecls plainBundle) == 1) "usePlain bundle should have 1 decl (Nat)"
    expect (all ((/= OhsAssumed) . ohbStatus) (ohsBindings plainBundle)) "usePlain bundle must drop unrelated OhsAssumed"
    _ <- expectRight (checkLinkedOhs True True True [] plainBundle) "verify usePlain bundle standalone"

    -- 6. Reject unknown and skipped --entry bindings.
    expectLeftWith "unknown --entry" (bundleLinkedOhs True ["noSuch"] linked) "unknown --entry must fail"
    expectLeftWith "cannot bundle skipped --entry" (bundleLinkedOhs True ["skippedTarget"] linked) "skipped --entry must fail"
    putStrLn "PASS TestOhsLink: standalone bundling and --entry tree-shaking (SlotEq preservation, OhsAssumed soundness, tamper rejection)"

-- | Count free de Bruijn variable references in an expression above @cutoff@.
countFreeVars :: Int -> Expr -> Int
countFreeVars = goE
  where
    goK c k = case k of
        KTy KClassSort h -> goT c h
        KTy (KClassVal h) t -> goT c h + goT c t
        KFun m k1 k2 -> goT c m + goK c k1 + goK (c + 1) k2
        KCoFun t1 t2 k -> goT c t1 + goT c t2 + goK (c + 1) k
    goT c t = case t of
        TVar x -> if natToInt x >= c then 1 else 0
        TSort -> 0
        TTypeHead _ r -> goT c r
        TLevity -> 0
        TLevVal _ -> 0
        TRuntimeRep -> 0
        TRepBoxed lv -> goT c lv
        TRepScalar _ -> 0
        TRepTuple rs -> sum (map (goT c) rs)
        TRepSum rs -> sum (map (goT c) rs)
        TStatePrim s -> goT c s
        TUnboxedTuple rs ts -> sum (map (goT c) rs) + sum (map (goT c) ts)
        TUnboxedSum rs ts -> sum (map (goT c) rs) + sum (map (goT c) ts)
        TMatchability -> 0
        TMultiplicity -> 0
        TMultOne -> 0
        TMultMany -> 0
        TMultMul p q -> goT c p + goT c q
        TSize -> 0
        TExtSize -> 0
        TSize0 -> 0
        TSizeUp i -> goT c i
        TSizeMax i j -> goT c i + goT c j
        TSizeFin i -> goT c i
        TSizeInfty -> 0
        TSizeLt _ i j -> goT c i + goT c j
        TSizeLe _ i j -> goT c i + goT c j
        TSizeSub a b -> goT c a + goT c b
        TDelayed _ mf i fn -> goT c mf + goT c i + goT c fn
        TSizeArr p b -> goT c p + goT c b
        TArr _ m mp h1 h2 a b -> goT c m + goT c mp + goT c h1 + goT c h2 + goT c a + goT c b
        TAll _ m k b -> goT c m + goK c k + goT (c + 1) b
        TExists _ k b -> goK c k + goT (c + 1) b
        TPi _ _ mp a b -> goT c mp + goT c a + goT (c + 1) b
        TCoArr k1 k2 l r b -> goK c k1 + goK c k2 + goT c l + goT c r + goT (c + 1) b
        TCoArrR l r b -> goT c l + goT c r + goT (c + 1) b
        TCon _ -> 0
        TFam _ args -> sum (map (goT c) args)
        THidden e -> goE c e
        TPrim _ -> 0
        TSolo field -> goT c field
        TApp f a -> goT c f + goT c a
        TCast u _ -> goT c u
        TCApp f _ -> goT c f
        TPro _ _ ts fs -> sum (map (goT c) ts) + sum (map (goT c) fs)
        TTm e -> goE c e
    goSM c sc = case sc of
        SMCoRefl t -> goT c t
        SMCoOne _ mf w ha hb a b -> goT c mf + goT c w + goT c ha + goT c hb + goT c a + goT c b
        SMCoArr _ mf mp ha hb sc1 sc2 -> goT c mf + goT c mp + goT c ha + goT c hb + goSM c sc1 + goSM c sc2
        SMCoAll _ mf k sc0 -> goT c mf + goK c k + goSM (c + 1) sc0
        SMCoPi _ _ mp a sc0 -> goT c mp + goT c a + goSM (c + 1) sc0
        SMCoTrans sc1 sc2 -> goSM c sc1 + goSM c sc2
    goCCS c sl = case sl of
        CCSlotFresh -> 0
        CCSlotClose tgt -> goCCT c tgt
    goCCT c tgt = case tgt of
        CCTCon _ pre post plans -> sum (map (goT c) pre) + sum (map (goT c) post) + sum (map (sum . map (goCCS c)) plans)
        CCTDelay mf fn -> goT c mf + goT c fn
        CCTArr _ mf mp a inner -> goT c mf + goT c mp + goT c a + goCCT c inner
    goE c e = case e of
        EVar x -> if natToInt x >= c then 1 else 0
        EMatch _ -> 0
        EMultOne -> 0
        EMultMany -> 0
        EMultMul p q -> goE c p + goE c q
        ESize0 -> 0
        ESizeUp x -> goE c x
        ESizeMax x y -> goE c x + goE c y
        ESizeFin x -> goE c x
        ESizeInfty -> 0
        ELam _ mp a b -> goT c mp + goT c a + goE (c + 1) b
        ELamR _ _ mp a b -> goT c mp + goT c a + goE (c + 1) b
        EApp f a -> goE c f + goE c a
        ETLam _ k b -> goK c k + goE (c + 1) b
        ETApp f t -> goE c f + goT c t
        ECoLam l r b -> goT c l + goT c r + goE (c + 1) b
        ECoLamR l r b -> goT c l + goT c r + goE (c + 1) b
        EPack d w b -> goT c d + goT c w + goE c b
        EUnpackPack mp d w p b -> goT c mp + goT c d + goT c w + goE c p + goE (c + 2) b
        EUnpackCase sc p r arms -> goT c sc + goE c p + goT c r + sum (map (goE (c + 1)) arms)
        EUnpackNested sc p r arms -> goT c sc + goE c p + goT c r + sum (map (goE (c + 2)) arms)
        EUnpack mp sc p r b -> goT c mp + goT c sc + goE c p + goT c r + goE (c + 2) b
        EPrivateField sc o q -> goT c sc + goE c o + goE c q
        EObservedCase sc o q r arms -> goT c sc + goE c o + goE c q + goT c r + sum (map (goE (c + 2)) arms)
        EObservedField sc o q -> goT c sc + goE c o + goE c q
        ECoApp f _ -> goE c f
        ECoAppR f _ -> goE c f
        ECast x _ -> goE c x
        ECastR x _ -> goE c x
        ESubMult x sc -> goE c x + goSM c sc
        ESizeOrdLam p b -> goT c p + goE (c + 1) b
        ESizeSubLam a b body -> goT c a + goT c b + goE (c + 1) body
        ESizeOrdApp f _ -> goE c f
        ESizeSubApp f _ -> goE c f
        EDelay _ i fn x -> goT c i + goT c fn + goE c x
        EForce j _ x -> goT c j + goE c x
        ECoerceSize x _ -> goE c x
        ECloseCo tgt body -> goCCT c tgt + goE (c + 1) body
        ECon _ _ ts _ xs _ es -> sum (map (goT c) ts) + sum (map (goT c) xs) + sum (map (goE c) es)
        ECase mp s r alts -> goT c mp + goE c s + goT c r + sum (map (goE c) alts)
        ECaseMatch s r m u -> goE c s + goT c r + goE c m + goE c u
        ECaseR mp i s _ r alts -> goT c mp + goT c i + goE c s + goT c r + sum (map (goE c) alts)
        EIntAdd _ a b -> goE c a + goE c b
        EPrimOp1 _ _ a -> goE c a
        EPrimOp2 _ _ a b -> goE c a + goE c b
        EUTuple rs ts es -> sum (map (goT c) rs) + sum (map (goT c) ts) + sum (map (goE c) es)
        ECaseUTuple s r arm -> goE c s + goT c r + goE c arm
        EUSum rs ts _ e0 -> sum (map (goT c) rs) + sum (map (goT c) ts) + goE c e0
        ECaseUSum s r arms -> goE c s + goT c r + sum (map (goE c) arms)
        ESolo field -> goE c field
        ECaseSolo p arm -> goE c p + goE c arm
        ECaseLit s r _ arms def -> goE c s + goT c r + sum (map (goE (c + 1)) arms) + goE (c + 1) def
        ELet mp a x b -> goT c mp + goT c a + goE c x + goE (c + 1) b
        EFix a x -> goT c a + goE (c + 1) x
        ELit _ -> 0
        ETy t -> goT c t
        EAbsurd r _ -> goT c r

tamperFirstWhere :: (OhsBinding -> Bool) -> [OhsBinding] -> Maybe [OhsBinding]
tamperFirstWhere _ [] = Nothing
tamperFirstWhere predB (b : bs)
    | predB b
    , Just e <- ohbBody b
    , Just e' <- mutate e =
        Just (b{ohbBody = Just e'} : bs)
    | otherwise = (b :) <$> tamperFirstWhere predB bs

-- | Test 8: End-to-end verification on real exported DepLinkUp.ohs and DepLinkDown.ohs.
testExportedPair :: FilePath -> FilePath -> IO ()
testExportedPair upPath downPath = do
    up <- readOhsFile upPath >>= flip expectRight ("read " ++ upPath)
    down <- readOhsFile downPath >>= flip expectRight ("read " ++ downPath)
    expect (ohsFileVersion up == ohsVersion && ohsFileVersion down == ohsVersion) "must use the current .ohs format"
    expect (ohsImportModules down == ["DepLinkUp"]) ("expected ohsImportModules = [\"DepLinkUp\"], got " ++ show (ohsImportModules down))
    expect (not (null (ohsGlobalImports down))) "expected non-empty ohsGlobalImports in DepLinkDown.ohs"
    expect
        (any (\gi -> ogiKey gi == GKBinding "DepLinkUp" "plus" && ogiSlot gi == SlotEq) (ohsGlobalImports down))
        "expected DepLinkDown.ohs to import (DepLinkUp.plus, SlotEq)"
    -- Round-trip encode/decode check for downstream .ohs with non-empty named tables.
    downBytes <- expectRight (encodeOhs down) "encode downstream"
    downRT <- expectRight (decodeOhs downBytes) "downstream round-trip decode"
    expect (downRT == down) "downstream .ohs round-trip mismatch"
    -- Confirm downstream bindings genuinely reference upstream virtual base slots rather than re-inlining!
    let countUpRefs _ [] = []
        countUpRefs localDepth (b : bs) =
            let n = case ohbBody b of
                    Just e -> countFreeVars localDepth e
                    Nothing -> 0
             in (ohbName b, n) : countUpRefs (localDepth + bindingSlotWidth (ohbStatus b)) bs
        upRefCounts = countUpRefs 0 (ohsBindings down)
        totalUpRefs = sum (map snd upRefCounts)
    expect (totalUpRefs > 0) ("expected downstream .ohs bindings to reference upstream slots, got " ++ show upRefCounts)
    -- Upstream exports plus as a transparent row with an eq ABI hash.
    let plusRows = [(ohbStatus b, isJust (ohbEqAbiHash b)) | b <- ohsBindings up, ohbName b == "plus"]
    expect (plusRows == [(OhsTransparent, True)]) ("expected plus as one transparent row with eq hash in DepLinkUp.ohs, got " ++ show plusRows)
    -- Downstream has no copy of the body of plus.
    let plusCopies = case [ohbBody b | b <- ohsBindings up, ohbName b == "plus"] of
            [Just plusBody] ->
                [ ohbName b
                | b <- ohsBindings down
                , show plusBody `isInfixOf` show (ohbType b)
                    || maybe False (\e -> show (eraseE plusBody) `isInfixOf` show (eraseE e)) (ohbBody b)
                ]
            _ -> []
    expect (null plusCopies) ("expected no copy of the body of plus in DepLinkDown.ohs, got copies in " ++ show plusCopies)
    -- Missing --dep must be rejected.
    expectLeftWith "missing imported .ohs dependency: DepLinkUp" (linkOhsModules [] down) "checking DepLinkDown.ohs without --dep must fail"
    -- Link and verify both modules from scratch!
    (linked, _) <- expectRight (checkLinkedOhs True True False [up] down) "end-to-end checkLinkedOhs"
    expect (moduleSlotWidth up > 0) "upstream must contribute telescope slots"
    -- Verify mutations on DepLinkDown bindings are rejected inside the linked CheckedEnv!
    envUp <- expectRight (verifyLinkedUpstreams True True False linked) "verifyLinkedUpstreams for mutations"
    let stepMut (env, rej, acc) b = case ohbStatus b of
            OhsSkipped -> pure (env, rej, acc)
            OhsAssumed -> case ohbType b of
                Just ty -> case extendAssumedInEnv env (ohbName b) ty (ohbReason b) of
                    CheckPassed env' _ _ -> pure (env', rej, acc)
                    CheckFailed env' msg -> expect False ("extendAssumed: " ++ msg) >> pure (env', rej, acc)
                    CheckScopeError msg -> expect False ("extendAssumed: " ++ msg) >> pure (env, rej, acc)
                Nothing -> expect False "missing assumed type" >> pure (env, rej, acc)
            st -> case (ohbType b, ohbBody b) of
                (Just ty, Just expr) -> do
                    let (rej', acc') = case mutate expr of
                            Nothing -> (rej, acc)
                            Just changed -> case inferInCheckedEnv env changed of
                                Just a | a == ty -> (rej, acc + 1)
                                _ -> (rej + 1, acc)
                    case checkAndExtendEnv env (ohbName b) st ty expr of
                        CheckPassed env' _ _ -> pure (env', rej', acc')
                        CheckFailed _ msg -> expect False ("unexpected failure: " ++ msg) >> pure (env, rej', acc')
                        CheckScopeError msg -> expect False ("unexpected scope error: " ++ msg) >> pure (env, rej', acc')
                _ -> expect False "missing verified type/body" >> pure (env, rej, acc)
    (_, mutRej, mutAcc) <- foldM stepMut (envUp, 0 :: Int, 0 :: Int) (lmBindings (loTarget linked))
    expect (mutAcc == 0 && mutRej > 0) ("expected mutations rejected > 0 and accepted == 0, got " ++ show (mutRej, mutAcc))
    -- Tamper transparent plus in DepLinkUp.ohs:
    --   (a) un-stamped fails disk ABI check in linkOhsModules;
    --   (b) re-stamped fails DepLinkDown's SlotEq ABI check!
    case tamperFirstWhere ((== OhsTransparent) . ohbStatus) (ohsBindings up) of
        Just badTransBinds -> do
            let upBadDisk = up{ohsBindings = badTransBinds, ohsKernelChecked = True}
            expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [upBadDisk] down) "un-stamped transparent tamper must fail disk ABI check"
            upRestamped <- expectRight (stampOhsAbiHashes upBadDisk) "restamp tampered transparent up"
            expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [upRestamped] down) "re-stamped transparent tamper must fail DepLinkDown SlotEq ABI check"
        Nothing -> expect False "no mutable transparent binding found in DepLinkUp.ohs"
    -- Tamper an opaque OhsVerified binding in DepLinkUp.ohs (with ohsKernelChecked = True!):
    --   valAbiHash is unchanged, so linking succeeds and kernel verification MUST reject it!
    case tamperFirstWhere ((== OhsVerified) . ohbStatus) (ohsBindings up) of
        Just badOpaqueBinds -> do
            let upBadOpaque = up{ohsBindings = badOpaqueBinds, ohsKernelChecked = True}
            expectLeftWith
                "verification failed in DepLinkUp"
                (checkLinkedOhs False False False [upBadOpaque] down)
                "tampered opaque DepLinkUp.ohs binding with checked=True must fail kernel check"
        Nothing -> expect False "no mutable verified binding found in DepLinkUp.ohs"
    -- Tamper a verified binding in DepLinkDown.ohs (setting ohsKernelChecked = True!) -> kernel must reject!
    case tamperFirstWhere (\b -> ohbStatus b == OhsVerified || ohbStatus b == OhsTransparent) (ohsBindings down) of
        Just badDownBinds -> do
            downTampered <- expectRight (stampOhsAbiHashes down{ohsBindings = badDownBinds, ohsKernelChecked = True}) "restamp tampered down"
            expectLeftWith "verification failed in DepLinkDown" (checkLinkedOhs False False False [up] downTampered) "tampered DepLinkDown.ohs with checked=True must fail"
        Nothing -> expect False "no mutable binding found in DepLinkDown.ohs"
    -- Verify on-disk -I auto-discovery and real-Core tree-shaken bundling on DepLinkUp/DepLinkDown.
    let parentDir p = case dropWhile (/= '/') (reverse p) of
            "" -> "."
            '/' : rest -> if null rest then "/" else reverse rest
            rest -> reverse rest
    autoUps <- discoverOhsDeps [parentDir upPath] [] down >>= flip expectRight "on-disk discoverOhsDeps for DepLinkDown"
    expect (map ohsModuleName autoUps == ["DepLinkUp"]) ("expected [DepLinkUp], got " ++ show (map ohsModuleName autoUps))
    fullReal <- expectRight (bundleLinkedOhs True [] linked) "full real bundle DepLinkDown"
    shakenReal <- expectRight (bundleLinkedOhs True ["succViaId"] linked) "tree-shaken real bundle DepLinkDown.succViaId"
    expect
        (length (ohsBindings shakenReal) < length (ohsBindings fullReal) && length (ohsDecls shakenReal) < length (ohsDecls fullReal))
        ( "expected tree-shaken succViaId bundle to shrink both bindings and decls: shaken="
            ++ show (length (ohsBindings shakenReal), length (ohsDecls shakenReal))
            ++ " full="
            ++ show (length (ohsBindings fullReal), length (ohsDecls fullReal))
        )
    _ <- expectRight (checkLinkedOhs True True False [] shakenReal) "verify real tree-shaken succViaId bundle standalone"
    putStrLn
        ( "PASS TestOhsLink: exported pair verified ("
            ++ show totalUpRefs
            ++ " upstream variable references, "
            ++ show mutRej
            ++ " downstream mutations rejected, ABI + kernel tampers rejected, -I discovery + bundle verified)"
        )

-- | Exercise v19 DeclRegistered round-trip, linking, bundling, and adversarial controls.
testRegisteredNeutralV19 :: IO ()
testRegisteredNeutralV19 = do
    let builtin = R.NameKey R.DataName "ghc-internal" "GHC.Internal.Types"
        matchable = R.Head (builtin "Matchable") []
        unmatchable = R.Head (builtin "Unmatchable") []
        many = R.Head (builtin "Many") []
        funT a b = R.Fun R.TypeToType matchable many a b
        funU a b = R.Fun R.TypeToType unmatchable many a b
        forAllInferred a b = R.Forall R.InferredProgrammatic matchable a b
        -- Header: forall {obj :: Type} {hom :: obj -> obj -> Type} {a :: obj} {b :: obj}. hom a b -> hom a b -> Type
        morEqKind =
            forAllInferred R.Lifted
                $ forAllInferred (funT (R.Bound 0) (funT (R.Bound 0) R.Lifted))
                $ forAllInferred (R.Bound 1)
                $ forAllInferred (R.Bound 2)
                $ funU (R.App (R.App (R.Bound 2) (R.Bound 1)) (R.Bound 0))
                $ funU (R.App (R.App (R.Bound 2) (R.Bound 1)) (R.Bound 0)) R.Lifted
        unitId = "test-cat-0.1"
        famMod = "Test.Cat"
        famOcc = "MorEq"
        famName = R.NameKey R.TypeName unitId famMod famOcc
        famKey = DKRegisteredFamily unitId famMod famOcc
        haskHead = R.NameKey R.TypeName unitId famMod "Hask"
        haskEqHead = R.NameKey R.TypeName unitId famMod "HaskEq"
        altHaskEqHead = R.NameKey R.TypeName unitId famMod "AltHaskEq"
        prodHead = R.NameKey R.TypeName unitId famMod "ProdCat"
        prodEqHead = R.NameKey R.TypeName unitId famMod "ProdEq"
        staleProdEqHead = R.NameKey R.TypeName unitId famMod "StaleProdEq"
        rowHask rhsHead =
            R.Row
                (R.NameKey R.TypeName unitId famMod "D:R:MorEqHask")
                [ R.Capture R.Nominal R.Lifted
                , R.Capture R.Nominal R.Lifted
                , R.Capture R.Nominal (funU (R.Bound 1) (R.Bound 0))
                , R.Capture R.Nominal (funU (R.Bound 2) (R.Bound 1))
                ]
                [R.Lifted, R.Head haskHead [], R.Bound 3, R.Bound 2, R.Bound 1, R.Bound 0]
                (R.Head rhsHead [R.Bound 3, R.Bound 2, R.Bound 1, R.Bound 0])
        rowProd rhsHead =
            R.Row
                (R.NameKey R.TypeName unitId famMod "D:R:MorEqProd")
                [ R.Capture R.Nominal R.Lifted
                , R.Capture R.Nominal (funT (R.Bound 0) (funT (R.Bound 0) R.Lifted))
                , R.Capture R.Nominal (R.Bound 1)
                , R.Capture R.Nominal (R.Bound 2)
                , R.Capture R.Nominal (R.App (R.App (R.Bound 2) (R.Bound 1)) (R.Bound 0))
                , R.Capture R.Nominal (R.App (R.App (R.Bound 3) (R.Bound 2)) (R.Bound 1))
                ]
                [R.Bound 5, R.Head prodHead [R.Bound 4], R.Bound 3, R.Bound 2, R.Bound 1, R.Bound 0]
                (R.Head rhsHead [R.Bound 5, R.Bound 4, R.Bound 3, R.Bound 2, R.Bound 1, R.Bound 0])
        canonicalReg =
            R.Registry
                { R.registryName = famName
                , R.registryMode = R.Open
                , R.registryKind = morEqKind
                , R.registryRoles = replicate 6 R.Nominal
                , R.registryRows = [rowHask haskEqHead, rowProd prodEqHead]
                }
        refs = Map.singleton famName canonicalReg
    -- Confirm the stale unused row mutation preserves the compact code while changing the name table.
    let staleReg = canonicalReg{R.registryRows = [rowHask haskEqHead, rowProd staleProdEqHead]}
    (canonNames, canonCode) <- expectRight (registryCode canonicalReg) "canonical registry code"
    (staleNames, staleCode) <- expectRight (registryCode staleReg) "stale registry code"
    expect (canonCode == staleCode && canonNames /= staleNames) "stale unused row must collide on compact code while differing in name table"
    validated <- expectRight (validateRegisteredRegistry defaultHeaderPrimitives canonicalReg) "validate canonical MorEq registry"
    let params = registeredParameters validated
        n3 = Succ n2
        n4 = Succ n3
        n5 = Succ n4
        n6 = Succ n5
        eqMorKey = DKTyCon "Test.Functor" "EqMor" []
        eqMorDecl = MkNewDecl params (TFam n0 [TVar n5, TVar n4, TVar n3, TVar n2, TVar n1, TVar n0])
        -- unEqMor :: forall obj hom a b f g. EqMor obj hom a b f g -> MorEq obj hom a b f g
        mkForallKs [] body = body
        mkForallKs (k : ks) body = TAll ModeP uFlag k (mkForallKs ks body)
        mkTLamKs [] body = body
        mkTLamKs (k : ks) body = ETLam ModeP k (mkTLamKs ks body)
        unEqMorTy =
            mkForallKs params $
                tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (tConApp n1 [TVar n5, TVar n4, TVar n3, TVar n2, TVar n1, TVar n0])
                    (TFam n0 [TVar n5, TVar n4, TVar n3, TVar n2, TVar n1, TVar n0])
        unEqMorBody =
            mkTLamKs params $
                ELam
                    ModeP
                    TMultMany
                    (tConApp n1 [TVar n5, TVar n4, TVar n3, TVar n2, TVar n1, TVar n0])
                    (ECastR (EVar n0) (RCoNew n1 [TVar n6, TVar n5, TVar n4, TVar n3, TVar n2, TVar n1]))
        unEqMorBind = mkBind "Test.Functor" "unEqMor" OhsVerified (Just unEqMorTy) (Just unEqMorBody)
        mkRegEntry dk reg = DeclRegistered dk reg zeroFingerprint
    -- 1. Round-trip v19 artifact containing DeclRegistered + EqMor + unEqMor.
    funMod <- mkMod "Test.Functor" [] [mkRegEntry famKey canonicalReg, mkDef eqMorKey eqMorDecl] [] [unEqMorBind]
    funBytes <- expectRight (encodeOhs funMod) "encode v19 DeclRegistered module"
    funStats <- expectRight (inspectOhsBytes funBytes) "inspect v19 DeclRegistered bytes"
    expect (stVersion funStats == ohsVersion && stDeclRegisteredCount funStats == 1) "inspect must report v19 and 1 registered decl"
    funDecoded <- expectRight (decodeOhs funBytes) "decode v19 DeclRegistered bytes"
    expect (funDecoded == funMod) "v19 DeclRegistered round-trip mismatch"
    -- 2. Positive check with independent canonical refs; negative check without refs.
    (linkedFun, _) <- expectRight (checkLinkedOhsWithRefs refs True False True [] funDecoded) "verify v19 DeclRegistered with refs"
    expectLeftWith "missing canonical registry reference" (checkLinkedOhs True False True [] funDecoded) "empty refs must reject DeclRegistered"
    -- 3. Surface renderer refuses DeclRegistered.
    expectLeftWith "registered neutral" (renderOhsToDhs Nothing funDecoded) ".dhs renderer must reject DeclRegistered"
    -- 4. Reject RegisteredNeutral inside DeclDef and non-closed parameter kinds in remapDecl.
    linkedTok <- maybe (fail "expected valid token") pure (linkRegistryToken (RegistryToken [n1] params) (RegistryToken [n1] params))
    let badDeclDefMod = funMod{ohsDecls = [mkDef (DKTyCon famMod famOcc []) (MkFamilyDecl params (RegisteredNeutral linkedTok) [])]}
    expectLeftWith "RegisteredNeutral" (encodeOhs badDeclDefMod) "encodeOhs must reject RegisteredNeutral inside DeclDef"
    expectLeftWith "RegisteredNeutral" (computeDeclAbiHashes (ohsDecls badDeclDefMod)) "computeDeclAbiHashes must reject RegisteredNeutral inside DeclDef"
    expectLeftWith "RegisteredNeutral" (validateOhsTarget badDeclDefMod) "validateOhsTarget must reject RegisteredNeutral inside DeclDef"
    let badDeclDefKeyMod = funMod{ohsDecls = [mkDef famKey (MkDecl [] [])]}
    expectLeftWith "DKRegisteredFamily" (encodeOhs badDeclDefKeyMod) "encodeOhs must reject DKRegisteredFamily inside DeclDef"
    nonClosedTok <-
        maybe
            (fail "expected non-closed test token")
            pure
            (linkRegistryToken (RegistryToken [n1] [kVal (TCon n0)]) (RegistryToken [n1] [kVal (TCon n0)]))
    expectLeftWith
        "non-closed parameter kinds"
        (remapDecl (IntMap.singleton 0 1) (MkFamilyDecl [kVal (TCon n0)] (RegisteredNeutral nonClosedTok) []))
        "remapDecl must reject RegisteredNeutral with non-closed parameter kinds"
    -- 5. Adversarial registry controls: stale unused row (colliding compact code), switched Hask RHS, out-of-scope bound var, wrong unit, wrong key.
    staleMod <- mkMod "Test.Stale" [] [mkRegEntry famKey staleReg, mkDef eqMorKey eqMorDecl] [] [unEqMorBind]
    expectLeftWith "canonical registry mismatch" (checkLinkedOhsWithRefs refs False False False [] staleMod) "stale unused row colliding on compact code must fail"
    let switchedHaskReg = canonicalReg{R.registryRows = [rowHask altHaskEqHead, rowProd prodEqHead]}
    switchedMod <- mkMod "Test.SwitchedHask" [] [mkRegEntry famKey switchedHaskReg, mkDef eqMorKey eqMorDecl] [] [unEqMorBind]
    expectLeftWith "canonical registry mismatch" (checkLinkedOhsWithRefs refs False False False [] switchedMod) "switched Hask RHS must fail"
    let badScopeRow = R.Row (R.NameKey R.TypeName unitId famMod "D:R:BadScope") [] [R.Bound 99, R.Bound 99, R.Bound 99, R.Bound 99, R.Bound 99, R.Bound 99] R.Lifted
        badScopeReg = canonicalReg{R.registryRows = [badScopeRow]}
        badScopeMod = funMod{ohsDecls = [mkRegEntry famKey badScopeReg]}
    expectLeftWith "out-of-scope" (encodeOhs badScopeMod) "out-of-scope bound var must fail encodeOhs"
    expectLeftWith "out-of-scope" (computeDeclAbiHashes (ohsDecls badScopeMod)) "out-of-scope bound var must fail computeDeclAbiHashes"
    let foreignUnit = "foreign-cat-0.9"
        foreignKey = DKRegisteredFamily foreignUnit famMod famOcc
        foreignReg = canonicalReg{R.registryName = R.NameKey R.TypeName foreignUnit famMod famOcc}
    foreignMod <- mkMod "Test.ForeignUnit" [] [mkRegEntry foreignKey foreignReg, mkDef eqMorKey eqMorDecl] [] [unEqMorBind]
    expectLeftWith "missing canonical registry reference" (checkLinkedOhsWithRefs refs False False False [] foreignMod) "foreign unit must fail against canonical refs"
    let mismatchedKeyMod = funMod{ohsDecls = [mkRegEntry foreignKey canonicalReg]}
    expectLeftWith "disagrees with portable registry name" (encodeOhs mismatchedKeyMod) "mismatched DKRegisteredFamily vs registryName must fail"
    -- 6. Duplicate heads (single-module and cross-module) vs allowed kind-specialized sibling.
    let unspecKey = DKTyCon famMod famOcc (replicate 6 Nothing)
        unspecDecl = MkFamilyDecl params OpenEquations []
        dupSameMod = funMod{ohsDecls = [mkRegEntry famKey canonicalReg, mkDef unspecKey unspecDecl]}
    expectLeftWith "duplicate head" (computeDeclAbiHashes (ohsDecls dupSameMod)) "single-module duplicate registered/unspecialized head must fail"
    let dupUnitMod = funMod{ohsDecls = [mkRegEntry famKey canonicalReg, mkRegEntry foreignKey foreignReg]}
    expectLeftWith "duplicate head" (computeDeclAbiHashes (ohsDecls dupUnitMod)) "single-module duplicate unit registered head must fail"
    upUnspec <- mkMod "Test.UpUnspec" [] [mkDef unspecKey unspecDecl] [] []
    expectLeftWith "duplicate head" (linkOhsModulesWithRefs refs [upUnspec] funDecoded) "cross-module unspecialized + registered duplicate head must fail"
    let bothRefs = Map.insert (R.registryName foreignReg) foreignReg refs
    upForeign <- mkMod "Test.UpForeign" [] [mkRegEntry foreignKey foreignReg] [] []
    expectLeftWith "duplicate head" (linkOhsModulesWithRefs bothRefs [upForeign] funDecoded) "cross-module two-unit duplicate head must fail"
    let specKey = DKTyCon famMod famOcc (Just (BS.pack [1]) : replicate 5 Nothing)
        specDecl = MkFamilyDecl [kType] OpenEquations []
    upSpec <- mkMod "Test.UpSpec" [] [mkDef specKey specDecl] [] []
    _ <- expectRight (checkLinkedOhsWithRefs refs False False False [upSpec] funDecoded) "kind-specialized DKTyCon sibling may coexist with RegisteredNeutral"
    -- 7. Cross-module DeclImport, missing import refusal, and diamond deduplication.
    upOwner <- mkMod famMod [] [mkRegEntry famKey canonicalReg] [] []
    impFam <- declImportFrom upOwner famKey
    downImp <- mkMod "Test.DownImp" [famMod] [impFam, mkDef eqMorKey eqMorDecl] [] [unEqMorBind]
    _ <- expectRight (checkLinkedOhsWithRefs refs False False False [upOwner] downImp) "cross-module DeclImport of registered family must verify"
    expectLeftWith "missing imported" (linkOhsModulesWithRefs refs [] downImp{ohsImportModules = []}) "missing registered DeclImport must fail"
    branchB <- mkMod "Test.BranchB" [] [mkRegEntry famKey canonicalReg] [] []
    branchC <- mkMod "Test.BranchC" [] [mkRegEntry famKey canonicalReg, mkDef eqMorKey eqMorDecl] [] [unEqMorBind]
    _ <- expectRight (checkLinkedOhsWithRefs refs False False False [branchB] branchC) "diamond deduplication of identical DeclRegistered must verify"
    -- 8. Standalone bundling preserves DeclRegistered and still requires external canonical refs.
    bundled <- expectRight (bundleLinkedOhs True ["unEqMor"] linkedFun) "bundle RegisteredNeutral module"
    expect (any (\case DeclRegistered{} -> True; _ -> False) (ohsDecls bundled)) "bundle must preserve DeclRegistered"
    bundledBytes <- expectRight (encodeOhs bundled) "encode bundled RegisteredNeutral"
    bundledRT <- expectRight (decodeOhs bundledBytes) "decode bundled RegisteredNeutral"
    _ <- expectRight (checkLinkedOhsWithRefs refs False False False [] bundledRT) "bundled RegisteredNeutral must verify with refs"
    expectLeftWith "missing canonical registry reference" (checkLinkedOhs False False False [] bundledRT) "bundled RegisteredNeutral must fail without refs"
    -- 9. Restamped body mutation must be rejected by the kernel.
    let badBody = mkTLamKs params (ELam ModeP TMultMany (tConApp n1 [TVar n5, TVar n4, TVar n3, TVar n2, TVar n1, TVar n0]) (EVar n0))
        mutatedBind = unEqMorBind{ohbBody = Just badBody}
    mutatedMod <-
        expectRight
            (stampOhsAbiHashes funDecoded{ohsBindings = [mutatedBind], ohsKernelChecked = True})
            "restamp mutated RegisteredNeutral body"
    expectLeftWith "verification failed in Test.Functor" (checkLinkedOhsWithRefs refs False False False [] mutatedMod) "restamped body mutation must fail in kernel"
    putStrLn "PASS TestOhsLink: v19 RegisteredNeutral round-trip, bundling, diamond dedup, and 15 adversarial controls"

-- | Exercise v20 MkIdxFamilyDecl round-trip, cross-module remapping, bundling, and adversarial controls.
testIdxFamilyV20 :: IO ()
testIdxFamilyV20 = do
    let n3 = Succ n2
        n4 = Succ n3
        n5 = Succ n4
        n6 = Succ n5
        kF = KFun (TTm (EMatch Matchable)) kType kType
        -- Upstream declarations (indices 0..3):
        -- 0: MonadSpec, 1: PureOp (MkIdxFamilyDecl), 2: MonadWitness, 3: LawfulMonad
        monadSpecKey = DKTyCon "Test.Monad" "MonadSpec" [Nothing, Nothing]
        pureOpKey = DKTyCon "Test.Monad" "PureOp" [Nothing, Nothing, Nothing]
        monadWitKey = DKTyCon "Test.Monad" "MonadWitness" [Nothing, Nothing, Nothing]
        lawfulMonadKey = DKTyCon "Test.Monad" "LawfulMonad" [Nothing]
        monadSpecDeclUp = MkFamilyDecl [kF, kType] OpenEquations []
        pureOpParams = [kF, kType, kVal (TVar n0)]
        pureOpDeclUp = MkIdxFamilyDecl pureOpParams (TFam n0 [TVar n2, TVar n1]) OpenEquations []
        monadWitDeclUp = MkFamilyDecl [kF, kType, kVal (TFam n0 [TVar n1, TVar n0])] OpenEquations []
        mPureWMethodTyUp =
            TAll
                ModeP
                unmatchableTy
                kType
                (TPi ModeP Required TMultMany (TVar n0) (TFam n2 [TVar n2, TVar n1, TFam n1 [TVar n2, TVar n1, TVar n0]]))
        lawfulMonadDeclUp = MkDecl [kF] [MkCon [SField TMultMany mPureWMethodTyUp]]
        mkDef dk d = DeclDef dk d zeroFingerprint
        mkMod nm imps ds gimps bs =
            expectRight
                ( stampOhsAbiHashes
                    OhsModule
                        { ohsFileVersion = ohsVersion
                        , ohsTargetWidth = Nothing
                        , ohsModuleName = nm
                        , ohsOptLevel = 0
                        , ohsSafeMode = "normal"
                        , ohsImportModules = imps
                        , ohsDecls = ds
                        , ohsGlobalImports = gimps
                        , ohsBindings = bs
                        , ohsKernelChecked = True
                        }
                )
                ("stamp " ++ nm)
    upMod <-
        mkMod
            "Test.Monad"
            []
            [ mkDef monadSpecKey monadSpecDeclUp
            , mkDef pureOpKey pureOpDeclUp
            , mkDef monadWitKey monadWitDeclUp
            , mkDef lawfulMonadKey lawfulMonadDeclUp
            ]
            []
            []
    -- Downstream module uses REVERSED / non-prefix indices for imports + self-recursive IdentityT PureOp rule:
    -- 0: IdentityT, 1: IdentityTSpec, 2: IdentityTWitness, 3: LawfulMonad (import), 4: MonadWitness (import), 5: MonadSpec (def with IdentityT eq), 6: PureOp (def with IdentityT eq)
    let identityTKey = DKTyCon "Test.IdentityT" "IdentityT" [Nothing, Nothing]
        identityTSpecKey = DKTyCon "Test.IdentityT" "IdentityTSpec" [Nothing, Nothing]
        identityTWitKey = DKTyCon "Test.IdentityT" "IdentityTWitness" [Nothing, Nothing, Nothing]
        monadSpecDownKey = DKTyCon "Test.IdentityT" "MonadSpecInst" [Nothing, Nothing]
        pureOpDownKey = DKTyCon "Test.IdentityT" "PureOpInst" [Nothing, Nothing, Nothing]
        identityTDecl = MkNewDecl [kF, kType] (TApp (TVar n1) (TVar n0))
        monadSpecDown =
            MkFamilyDecl
                [kF, kType]
                OpenEquations
                [MkFamilyRule [kF, kType] [Constructor n0 [Capture], Capture] (tConApp n1 [TVar n1, TVar n0])]
        identityTSpecDecl = MkDecl [kF, kType] [MkCon [SField TMultMany (TFam n5 [TVar n1, TVar n0])]]
        pureOpRhsDown =
            TTm
                ( ECast
                    (ECon n1 n0 [TVar n2, TVar n1] [TagTm] [] [] [ETy (TFam n6 [TVar n2, TVar n1, TVar n0])])
                    (CoSym (CoFamily n5 n0 [TVar n2, TVar n1] [tConApp n0 [TVar n2], TVar n1]))
                )
        pureOpDown =
            MkIdxFamilyDecl
                pureOpParams
                (TFam n5 [TVar n2, TVar n1])
                OpenEquations
                [MkFamilyRule pureOpParams [Constructor n0 [Capture], Capture, Capture] pureOpRhsDown]
        identityTWitDecl =
            MkDecl
                [kF, kType, kVal (tConApp n1 [TVar n1, TVar n0])]
                [ MkCon
                    [ SEx (kVal (TFam n5 [TVar n2, TVar n1]))
                    , SEq (kVal (tConApp n1 [TVar n3, TVar n2])) (kVal (tConApp n1 [TVar n3, TVar n2])) (MkEqn (TVar n1) (TPro n1 n0 [TVar n3, TVar n2] [TVar n0]))
                    , SField TMultMany (TFam n4 [TVar n4, TVar n3, TVar n1])
                    ]
                ]
        -- Binding using imported LawfulMonad (3), MonadWitness (4), and local PureOp (6) / MonadSpec (5) is checked via a single self-contained module too.
        -- First test cross-module import of PureOp (upMod idx 1 -> downMod idx 0) and LawfulMonad (upMod idx 3 -> downMod idx 1):
        impMap = Map.fromList [(declEntryKey e, declEntryHash e) | e <- ohsDecls upMod]
        impOf dk = DeclImport dk (impMap Map.! dk)
        -- Cross-module binding: forall m. LawfulMonad m -> forall a. foreach (x :: a) -> MonadWitness m a (PureOp m a x)
        -- Local indices in crossMod: 0 = LawfulMonad (imp), 1 = PureOp (imp), 2 = MonadWitness (imp), 3 = MonadSpec (imp)
        crossTy =
            TAll
                ModeP
                unmatchableTy
                kF
                ( tArrLifted
                    ModeP
                    unmatchableTy
                    TMultMany
                    (tConApp n0 [TVar n0])
                    ( TAll
                        ModeP
                        unmatchableTy
                        kType
                        (TPi ModeP Required TMultMany (TVar n0) (TFam n2 [TVar n2, TVar n1, TFam n1 [TVar n2, TVar n1, TVar n0]]))
                    )
                )
        crossBody =
            ETLam
                ModeP
                kF
                ( ELam
                    ModeP
                    TMultMany
                    (tConApp n0 [TVar n0])
                    ( ETLam
                        ModeP
                        kType
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            (TVar n0)
                            ( ECase
                                TMultMany
                                (EVar n2)
                                (TFam n2 [TVar n3, TVar n1, TFam n1 [TVar n3, TVar n1, TVar n0]])
                                [ ELam
                                    ModeP
                                    TMultMany
                                    ( TAll
                                        ModeP
                                        unmatchableTy
                                        kType
                                        (TPi ModeP Required TMultMany (TVar n0) (TFam n2 [TVar n5, TVar n1, TFam n1 [TVar n5, TVar n1, TVar n0]]))
                                    )
                                    (EApp (ETApp (EVar n0) (TVar n2)) (EVar n1))
                                ]
                            )
                        )
                    )
                )
        crossBind =
            OhsBinding
                { ohbName = "callPureW"
                , ohbKey = GKBinding "Test.Cross" "callPureW"
                , ohbStatus = OhsVerified
                , ohbType = Just crossTy
                , ohbBody = Just crossBody
                , ohbReason = ""
                , ohbValAbiHash = zeroFingerprint
                , ohbEqAbiHash = Nothing
                }
    crossMod <-
        mkMod
            "Test.Cross"
            ["Test.Monad"]
            [impOf lawfulMonadKey, impOf pureOpKey, impOf monadWitKey, impOf monadSpecKey]
            []
            [crossBind]
    -- 1. v20 wire round-trip and inspectOhsBytes.
    upBytes <- expectRight (encodeOhs upMod) "encode v20 MkIdxFamilyDecl upstream"
    upStats <- expectRight (inspectOhsBytes upBytes) "inspect v20 MkIdxFamilyDecl bytes"
    expect (stVersion upStats == ohsVersion) "inspect must report current ohsVersion"
    upRT <- expectRight (decodeOhs upBytes) "decode v20 MkIdxFamilyDecl upstream"
    expect (upRT == upMod) "v20 MkIdxFamilyDecl upstream round-trip mismatch"
    -- 2. Cross-module non-prefix remapping and verification in GHC-free reader.
    (linkedCross, _) <- expectRight (checkLinkedOhs True False True [upRT] crossMod) "verify cross-module MkIdxFamilyDecl with non-prefix remapping"
    -- 3. Standalone bundling preserves MkIdxFamilyDecl and verifies without upstream.
    bundled <- expectRight (bundleLinkedOhs True ["callPureW"] linkedCross) "bundle MkIdxFamilyDecl module"
    bundledBytes <- expectRight (encodeOhs bundled) "encode bundled MkIdxFamilyDecl"
    bundledRT <- expectRight (decodeOhs bundledBytes) "decode bundled MkIdxFamilyDecl"
    _ <- expectRight (checkLinkedOhs False False False [] bundledRT) "verify bundled MkIdxFamilyDecl standalone"
    -- 4. Self-recursive MkIdxFamilyDecl module (IdentityT PureOp) round-trip + verify.
    let selfModDecls =
            [ mkDef identityTKey identityTDecl
            , mkDef identityTSpecKey identityTSpecDecl
            , mkDef identityTWitKey identityTWitDecl
            , mkDef (DKTyCon "Test.IdentityT" "LawfulMonad" [Nothing]) (MkDecl [kF] [MkCon [SField TMultMany (TAll ModeP unmatchableTy kType (TPi ModeP Required TMultMany (TVar n0) (TFam n4 [TVar n2, TVar n1, TFam n6 [TVar n2, TVar n1, TVar n0]])))]])
            , mkDef (DKTyCon "Test.IdentityT" "MonadWitness" [Nothing, Nothing, Nothing]) (MkFamilyDecl [kF, kType, kVal (TFam n5 [TVar n1, TVar n0])] OpenEquations [])
            , mkDef monadSpecDownKey monadSpecDown
            , mkDef pureOpDownKey pureOpDown
            ]
        idTBody =
            ETLam
                ModeP
                kF
                ( ELam
                    ModeP
                    TMultMany
                    (tConApp n3 [TVar n0])
                    ( ETLam
                        ModeP
                        kType
                        ( ELamR
                            ModeP
                            Required
                            TMultMany
                            (TVar n0)
                            ( ECase
                                TMultMany
                                (EVar n2)
                                (tConApp n2 [TVar n3, TVar n1, TPro n1 n0 [TVar n3, TVar n1] [TFam n6 [TVar n3, TVar n1, TVar n0]]])
                                [ ELam
                                    ModeP
                                    TMultMany
                                    ( TAll
                                        ModeP
                                        unmatchableTy
                                        kType
                                        (TPi ModeP Required TMultMany (TVar n0) (TFam n4 [TVar n5, TVar n1, TFam n6 [TVar n5, TVar n1, TVar n0]]))
                                    )
                                    ( ECon
                                        n2
                                        n0
                                        [TVar n4, TVar n2, TPro n1 n0 [TVar n4, TVar n2] [TFam n6 [TVar n4, TVar n2, TVar n1]]]
                                        [TagTyK, TagCo, TagTm]
                                        [TFam n6 [TVar n4, TVar n2, TVar n1]]
                                        [RANom (CoRefl (TPro n1 n0 [TVar n4, TVar n2] [TFam n6 [TVar n4, TVar n2, TVar n1]]))]
                                        [EApp (ETApp (EVar n0) (TVar n2)) (EVar n1)]
                                    )
                                ]
                            )
                        )
                    )
                )
        idTTy =
            TAll
                ModeP
                unmatchableTy
                kF
                ( tArrLifted
                    ModeP
                    unmatchableTy
                    TMultMany
                    (tConApp n3 [TVar n0])
                    ( TAll
                        ModeP
                        unmatchableTy
                        kType
                        ( TPi
                            ModeP
                            Required
                            TMultMany
                            (TVar n0)
                            (tConApp n2 [TVar n2, TVar n1, TPro n1 n0 [TVar n2, TVar n1] [TFam n6 [TVar n2, TVar n1, TVar n0]]])
                        )
                    )
                )
        idTBind =
            OhsBinding
                { ohbName = "$fLawfulMonadIdentityT2"
                , ohbKey = GKBinding "Test.IdentityT" "$fLawfulMonadIdentityT2"
                , ohbStatus = OhsVerified
                , ohbType = Just idTTy
                , ohbBody = Just idTBody
                , ohbReason = ""
                , ohbValAbiHash = zeroFingerprint
                , ohbEqAbiHash = Nothing
                }
    selfMod <- mkMod "Test.IdentityT" [] selfModDecls [] [idTBind]
    selfBytes <- expectRight (encodeOhs selfMod) "encode self-recursive MkIdxFamilyDecl module"
    selfRT <- expectRight (decodeOhs selfBytes) "decode self-recursive MkIdxFamilyDecl module"
    expect (selfRT == selfMod) "self-recursive MkIdxFamilyDecl round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True False True [] selfRT) "verify $fLawfulMonadIdentityT2 in GHC-free reader"
    -- 5. Surface .dhs renderer explicitly rejects MkIdxFamilyDecl and CoAppE, and v20 round-trips CoAppE.
    expectLeftWith "index-valued type families" (renderOhsToDhs Nothing selfRT) ".dhs renderer must reject MkIdxFamilyDecl"
    let coAppEDirect =
            OhsBinding
                { ohbName = "coAppEDirect"
                , ohbKey = GKBinding "Test.CoAppE" "coAppEDirect"
                , ohbStatus = OhsVerified
                , ohbType =
                    Just
                        ( TAll
                            ModeP
                            uFlag
                            kType
                            ( TPi
                                ModeP
                                Required
                                TMultMany
                                (tArrLifted ModeP uFlag TMultMany (TVar n0) (TVar n0))
                                ( TPi
                                    ModeP
                                    Required
                                    TMultMany
                                    (TVar n1)
                                    (tArrLifted ModeP uFlag TMultMany (TCoArr (kVal (TVar n2)) (kVal (TVar n2)) (TTm (EApp (EVar n1) (EVar n0))) (TTm (EApp (EVar n1) (EVar n0))) (TVar n3)) (TVar n2))
                                )
                            )
                        )
                , ohbBody =
                    Just
                        ( ETLam
                            ModeP
                            kType
                            ( ELamR
                                ModeP
                                Required
                                TMultMany
                                (tArrLifted ModeP uFlag TMultMany (TVar n0) (TVar n0))
                                ( ELamR
                                    ModeP
                                    Required
                                    TMultMany
                                    (TVar n1)
                                    ( ELam
                                        ModeP
                                        TMultMany
                                        (TCoArr (kVal (TVar n2)) (kVal (TVar n2)) (TTm (EApp (EVar n1) (EVar n0))) (TTm (EApp (EVar n1) (EVar n0))) (TVar n3))
                                        (ECoApp (EVar n0) (CoAppE (CoRefl (TVar n2)) (CoRefl (TVar n1))))
                                    )
                                )
                            )
                        )
                , ohbReason = ""
                , ohbValAbiHash = zeroFingerprint
                , ohbEqAbiHash = Nothing
                }
    coAppEMod <- mkMod "Test.CoAppE" [] [] [] [coAppEDirect]
    coAppEBytes <- expectRight (encodeOhs coAppEMod) "encode v20 CoAppE module"
    coAppERT <- expectRight (decodeOhs coAppEBytes) "decode v20 CoAppE module"
    expect (coAppERT == coAppEMod) "v20 CoAppE round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True False True [] coAppERT) "verify v20 CoAppE module in GHC-free reader"
    expectLeftWith "CoAppE" (renderOhsToDhs Nothing coAppERT) ".dhs renderer must reject CoAppE"
    -- 6. Adversarial controls: RegisteredNeutral in MkIdxFamilyDecl DeclDef, non-closed res in remapDecl, ABI hash tamper on res, runtime ETy injection.
    linkedTok <- maybe (fail "expected valid token") pure (linkRegistryToken (RegistryToken [n1] pureOpParams) (RegistryToken [n1] pureOpParams))
    let badRegIdxMod = upMod{ohsDecls = [mkDef monadSpecKey monadSpecDeclUp, mkDef pureOpKey (MkIdxFamilyDecl pureOpParams (TFam n0 [TVar n2, TVar n1]) (RegisteredNeutral linkedTok) [])]}
    expectLeftWith "RegisteredNeutral" (encodeOhs badRegIdxMod) "encodeOhs must reject RegisteredNeutral in MkIdxFamilyDecl DeclDef"
    expectLeftWith "RegisteredNeutral" (computeDeclAbiHashes (ohsDecls badRegIdxMod)) "computeDeclAbiHashes must reject RegisteredNeutral in MkIdxFamilyDecl DeclDef"
    let remappedRegIdx =
            remapDecl
                (IntMap.singleton 0 1)
                (MkIdxFamilyDecl pureOpParams (TFam n0 [TVar n2, TVar n1]) (RegisteredNeutral linkedTok) [])
    expect
        (remappedRegIdx == Right (MkIdxFamilyDecl pureOpParams (TFam n1 [TVar n2, TVar n1]) (RegisteredNeutral linkedTok) []))
        "remapDecl must remap the result type of MkIdxFamilyDecl RegisteredNeutral"
    expectLeftWith
        "out of bounds"
        (remapDecl IntMap.empty (MkIdxFamilyDecl pureOpParams (TFam n0 [TVar n2, TVar n1]) (RegisteredNeutral linkedTok) []))
        "remapDecl must reject out-of-bounds result reference in MkIdxFamilyDecl RegisteredNeutral"
    nonClosedIdxTok <-
        maybe
            (fail "expected non-closed idx token")
            pure
            (linkRegistryToken (RegistryToken [n1] [kVal (TCon n0)]) (RegistryToken [n1] [kVal (TCon n0)]))
    expectLeftWith
        "non-closed parameter kinds"
        (remapDecl (IntMap.singleton 0 1) (MkIdxFamilyDecl [kVal (TCon n0)] (TVar n0) (RegisteredNeutral nonClosedIdxTok) []))
        "remapDecl must reject MkIdxFamilyDecl RegisteredNeutral with non-closed parameter kinds"
    -- Tamper upstream PureOp result type (MonadSpec m a -> TMatchability) and check ABI hash mismatch on link.
    tamperedUp <-
        mkMod
            "Test.Monad"
            []
            [ mkDef monadSpecKey monadSpecDeclUp
            , mkDef pureOpKey (MkIdxFamilyDecl pureOpParams TMatchability OpenEquations [])
            , mkDef monadWitKey monadWitDeclUp
            , mkDef lawfulMonadKey lawfulMonadDeclUp
            ]
            []
            []
    expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [tamperedUp] crossMod) "tampered MkIdxFamilyDecl result type must fail ABI hash check"
    -- Runtime ETy (TFam ...) body mutation + restamp must be rejected by kernel.
    let badRuntimeETyBody = ETLam ModeP kF (ELam ModeP TMultMany (tConApp n3 [TVar n0]) (ETLam ModeP kType (ELamR ModeP Required TMultMany (TVar n0) (ETy (TFam n6 [TVar n3, TVar n1, TVar n0])))))
    mutatedSelf <- expectRight (stampOhsAbiHashes selfRT{ohsBindings = [idTBind{ohbBody = Just badRuntimeETyBody}], ohsKernelChecked = True}) "restamp runtime ETy mutation"
    expectLeftWith "verification failed in Test.IdentityT" (checkLinkedOhs False False False [] mutatedSelf) "restamped runtime ETy body mutation must fail in kernel"
    putStrLn "PASS TestOhsLink: v20 MkIdxFamilyDecl round-trip, cross-module remapping, bundling, $fLawfulMonadIdentityT2, and 6 adversarial controls"

-- | Exercise v21 ParamPat + Repeat round-trip, non-prefix remapping, bundling, and adversarial controls.
testParamPatAndRepeatV21 :: IO ()
testParamPatAndRepeatV21 = do
    let n3 = Succ n2
        n4 = Succ n3
        n5 = Succ n4
        n6 = Succ n5
        n7 = Succ n6
        n8 = Succ n7
        n9 = Succ n8
        n10 = Succ n9
        n11 = Succ n10
        mFlag = TTm (EMatch Matchable)
        kF = KFun mFlag kType kType
        funU a b = tArrLifted ModeP uFlag TMultMany a b
        unitKey = DKTyCon "Test.V21Up" "Unit" []
        boolKey = DKTyCon "Test.V21Up" "Bool" []
        pairKey = DKTyCon "Test.V21Up" "Pair" []
        eitherKey = DKTyCon "Test.V21Up" "Either" []
        passAccKey = DKTyCon "Test.V21Up" "PassAcc" []
        throwOpKey = DKTyCon "Test.V21Up" "ThrowOp" []
        sameKey = DKTyCon "Test.V21Up" "Same" []
        idFamKey = DKTyCon "Test.V21Up" "IdFam" []
        boxKey = DKTyCon "Test.V21Up" "Box" []
        box2Key = DKTyCon "Test.V21Up" "Box2" []
        wrapAllKey = DKTyCon "Test.V21Up" "WrapAll" []
        extraKey = DKTyCon "Test.V21Down" "Extra" []
        unitDecl = MkDecl [] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        pairDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar n1), SField TMultMany (TVar n1)]]
        eitherDecl = MkDecl [kType, kType] [MkCon [SField TMultMany (TVar n1)], MkCon [SField TMultMany (TVar n0)]]
        passAccDeclAt dPair =
            let pair a b = tConApp dPair [a, b]
                passAccParams = [kType, kType, kVal (pair (pair (TVar n1) (funU (TVar n0) (TVar n0))) (TVar n0))]
                passAccBinds = [kType, kType, kVal (TVar n1), kVal (funU (TVar n1) (TVar n1)), kVal (TVar n2)]
                arrWW = PArr ModeP (PMatch Unmatchable) PMultMany (PVar n3) (PVar n3)
                pat =
                    Promoted
                        dPair
                        n0
                        [PCon dPair [PVar n4, arrWW], PVar n3]
                        [Promoted dPair n0 [PVar n4, arrWW] [Capture, Capture], Capture]
             in MkFamilyDecl passAccParams ClosedEquations [MkFamilyRule passAccBinds [Capture, Capture, pat] (TVar n4)]
        throwOpDeclAt dPair dEither =
            MkFamilyDecl
                [kType, kF]
                OpenEquations
                [ MkFamilyRule [kType] [Capture, Constructor dEither [Repeat n0]] (TVar n0)
                , MkFamilyRule [kType] [Capture, Constructor dPair [Repeat n0]] (TVar n0)
                ]
        sameDeclAt dUnit =
            MkFamilyDecl
                [kType, kType]
                ClosedEquations
                [ MkFamilyRule [kType] [Capture, Repeat n0] (TVar n0)
                , MkFamilyRule [kType, kType] [Capture, Capture] (TCon dUnit)
                ]
        idFamDecl = MkFamilyDecl [kType] ClosedEquations [MkFamilyRule [kType] [Capture] (TVar n0)]
        boxDecl = MkDecl [kType] [MkCon []]
        box2DeclAt dUnit = MkDecl [kType, kVal (TCon dUnit), kVal TMultiplicity] [MkCon []]
        wrapAllDeclAt dUnit dIdFam dBox dBox2 =
            MkFamilyDecl
                [kType, kVal (tConApp dBox2 [TFam dIdFam [TApp (TCon dBox) (TVar n0)], TPro dUnit n0 [] [], TMultOne])]
                ClosedEquations
                [ MkFamilyRule
                    [kType]
                    [ Capture
                    , Promoted
                        dBox2
                        n0
                        [PFam dIdFam [PApp (PCon dBox []) (PVar n0)], PPromoted dUnit n0 [] [], PMultOne]
                        []
                    ]
                    (TVar n0)
                ]
        upDecls =
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef pairKey pairDecl
            , mkDef eitherKey eitherDecl
            , mkDef passAccKey (passAccDeclAt n2)
            , mkDef throwOpKey (throwOpDeclAt n2 n3)
            , mkDef sameKey (sameDeclAt n0)
            , mkDef idFamKey idFamDecl
            , mkDef boxKey boxDecl
            , mkDef box2Key (box2DeclAt n0)
            , mkDef wrapAllKey (wrapAllDeclAt n0 n7 n8 n9)
            ]
    upMod <- mkMod "Test.V21Up" [] upDecls [] []
    -- 1. v21 wire round-trip and inspectOhsBytes.
    upBytes <- expectRight (encodeOhs upMod) "encode v21 ParamPat+Repeat upstream"
    upStats <- expectRight (inspectOhsBytes upBytes) "inspect v21 ParamPat+Repeat bytes"
    expect (stVersion upStats == ohsVersion) "inspect must report current ohsVersion"
    upRT <- expectRight (decodeOhs upBytes) "decode v21 ParamPat+Repeat upstream"
    expect (upRT == upMod) "v21 ParamPat+Repeat upstream round-trip mismatch"
    -- 2. Non-prefix cross-module remapping (Extra at 0 shifts every upstream decl by +1).
    let impOf k = declImportFrom upRT k
    downDecls <-
        sequence
            [ pure (mkDef extraKey unitDecl)
            , impOf unitKey -- 1
            , impOf boolKey -- 2
            , impOf pairKey -- 3
            , impOf eitherKey -- 4
            , impOf passAccKey -- 5
            , impOf throwOpKey -- 6
            , impOf sameKey -- 7
            , impOf idFamKey -- 8
            , impOf boxKey -- 9
            , impOf box2Key -- 10
            , impOf wrapAllKey -- 11
            ]
    let dUnit = TCon n1
        dBool = TCon n2
        dUnitVal = TPro n1 n0 [] []
        dTrueVal = TPro n2 n0 [] []
        dIdBool = TTm (ELam ModeP TMultMany dBool (EVar n0))
        dInnerPair = TPro n3 n0 [dUnit, funU dBool dBool] [dUnitVal, dIdBool]
        dOuterPair = TPro n3 n0 [tConApp n3 [dUnit, funU dBool dBool], dBool] [dInnerPair, dTrueVal]
        dPassArgs = [dUnit, dBool, dOuterPair]
        dPassCaps = [dUnit, dBool, dUnitVal, dIdBool, dTrueVal]
        dUnitCon = ECon n1 n0 [] [] [] [] []
        passBind =
            mkBind
                "Test.V21Down"
                "usePassAcc"
                OhsVerified
                (Just (TFam n5 dPassArgs))
                (Just (ECast dUnitCon (CoSym (CoFamily n5 n0 dPassCaps dPassArgs))))
        throwBind =
            mkBind
                "Test.V21Down"
                "useThrowOp"
                OhsVerified
                (Just (TFam n6 [dUnit, tConApp n4 [dUnit]]))
                (Just (ECast dUnitCon (CoSym (CoFamily n6 n0 [dUnit] [dUnit, tConApp n4 [dUnit]]))))
        sameBind =
            mkBind
                "Test.V21Down"
                "useSame"
                OhsVerified
                (Just (TFam n7 [dUnit, dUnit]))
                (Just (ECast dUnitCon (CoSym (CoFamily n7 n0 [dUnit] [dUnit, dUnit]))))
        dBox2Val = TPro n10 n0 [TFam n8 [TApp (TCon n9) dUnit], dUnitVal, TMultOne] []
        wrapAllBind =
            mkBind
                "Test.V21Down"
                "useWrapAll"
                OhsVerified
                (Just (TFam n11 [dUnit, dBox2Val]))
                (Just (ECast dUnitCon (CoSym (CoFamily n11 n0 [dUnit] [dUnit, dBox2Val]))))
    downMod <- mkMod "Test.V21Down" ["Test.V21Up"] downDecls [] [passBind, throwBind, sameBind, wrapAllBind]
    (linkedDown, _) <- expectRight (checkLinkedOhs True False True [upRT] downMod) "verify non-prefix remapped v21 ParamPat+Repeat module"
    -- 3. Standalone bundling + tree-shaking preserves ParamPat and Repeat.
    bundled <- expectRight (bundleLinkedOhs True ["usePassAcc", "useThrowOp", "useSame", "useWrapAll"] linkedDown) "bundle v21 ParamPat+Repeat module"
    bundledBytes <- expectRight (encodeOhs bundled) "encode bundled v21 module"
    bundledRT <- expectRight (decodeOhs bundledBytes) "decode bundled v21 module"
    _ <- expectRight (checkLinkedOhs False False False [] bundledRT) "verify bundled v21 module standalone"
    -- 4. Surface .dhs renderer explicitly rejects parameterized promoted patterns and Repeat.
    expectLeftWith "parameterized promoted family patterns" (renderOhsToDhs Nothing upRT) ".dhs renderer must reject ParamPat"
    repeatOnlyMod <-
        mkMod
            "Test.V21RepeatOnly"
            []
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef pairKey pairDecl
            , mkDef eitherKey eitherDecl
            , mkDef throwOpKey (throwOpDeclAt n2 n3)
            ]
            []
            []
    expectLeftWith "repeated family pattern variables" (renderOhsToDhs Nothing repeatOnlyMod) ".dhs renderer must reject Repeat"
    -- 5. Adversarial controls: tampered ParamPat / Repeat ABI hash mismatch.
    let badParamPatDecl =
            MkFamilyDecl
                [kType, kType, kVal (tConApp n2 [tConApp n2 [TVar n1, funU (TVar n0) (TVar n0)], TVar n0])]
                ClosedEquations
                [ MkFamilyRule
                    [kType, kType, kVal (TVar n1), kVal (funU (TVar n1) (TVar n1)), kVal (TVar n2)]
                    [ Capture
                    , Capture
                    , Promoted
                        n2
                        n0
                        [PCon n2 [PVar n4, PArr ModeP (PMatch Matchable) PMultMany (PVar n3) (PVar n3)], PVar n3]
                        [Promoted n2 n0 [PVar n4, PArr ModeP (PMatch Unmatchable) PMultMany (PVar n3) (PVar n3)] [Capture, Capture], Capture]
                    ]
                    (TVar n4)
                ]
    tamperedParamUp <-
        mkMod
            "Test.V21Up"
            []
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef pairKey pairDecl
            , mkDef eitherKey eitherDecl
            , mkDef passAccKey badParamPatDecl
            , mkDef throwOpKey (throwOpDeclAt n2 n3)
            , mkDef sameKey (sameDeclAt n0)
            , mkDef idFamKey idFamDecl
            , mkDef boxKey boxDecl
            , mkDef box2Key (box2DeclAt n0)
            , mkDef wrapAllKey (wrapAllDeclAt n0 n7 n8 n9)
            ]
            []
            []
    expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [tamperedParamUp] downMod) "tampered ParamPat must fail ABI hash check"
    let badRepeatDecl =
            MkFamilyDecl
                [kType, kF]
                OpenEquations
                [ MkFamilyRule [kType, kType] [Capture, Constructor n3 [Capture]] (TVar n1)
                , MkFamilyRule [kType] [Capture, Constructor n2 [Repeat n0]] (TVar n0)
                ]
    tamperedRepeatUp <-
        mkMod
            "Test.V21Up"
            []
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef pairKey pairDecl
            , mkDef eitherKey eitherDecl
            , mkDef passAccKey (passAccDeclAt n2)
            , mkDef throwOpKey badRepeatDecl
            , mkDef sameKey (sameDeclAt n0)
            , mkDef idFamKey idFamDecl
            , mkDef boxKey boxDecl
            , mkDef box2Key (box2DeclAt n0)
            , mkDef wrapAllKey (wrapAllDeclAt n0 n7 n8 n9)
            ]
            []
            []
    expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [tamperedRepeatUp] downMod) "tampered Repeat must fail ABI hash check"
    -- 6. Restamped body mutations in GHC-free reader: mismatched Repeat, mismatched ParamPat, closed Repeat skip.
    let forgedRepeatBind =
            mkBind
                "Test.V21Down"
                "forgedRepeat"
                OhsVerified
                (Just (TFam n6 [dUnit, tConApp n4 [dBool]]))
                (Just (ECast dUnitCon (CoSym (CoFamily n6 n0 [dUnit] [dUnit, tConApp n4 [dBool]]))))
    forgedRepeatMod <- expectRight (stampOhsAbiHashes downMod{ohsBindings = [forgedRepeatBind], ohsKernelChecked = True}) "stamp forgedRepeat"
    expectLeftWith "verification failed in Test.V21Down" (checkLinkedOhs False False False [upRT] forgedRepeatMod) "mismatched Repeat args must fail in GHC-free reader"
    let badOuterPair = TPro n3 n0 [tConApp n3 [dBool, funU dBool dBool], dBool] [TPro n3 n0 [dBool, funU dBool dBool] [dTrueVal, dIdBool], dTrueVal]
        forgedParamBind =
            mkBind
                "Test.V21Down"
                "forgedParamPat"
                OhsVerified
                (Just (TFam n5 [dUnit, dBool, badOuterPair]))
                (Just (ECast dUnitCon (CoSym (CoFamily n5 n0 dPassCaps [dUnit, dBool, badOuterPair]))))
    forgedParamMod <- expectRight (stampOhsAbiHashes downMod{ohsBindings = [forgedParamBind], ohsKernelChecked = True}) "stamp forgedParamPat"
    expectLeftWith "verification failed in Test.V21Down" (checkLinkedOhs False False False [upRT] forgedParamMod) "mismatched ParamPat args must fail in GHC-free reader"
    let forgedSkipBind =
            mkBind
                "Test.V21Down"
                "forgedSkipRepeat"
                OhsVerified
                (Just (TFam n7 [dUnit, dBool]))
                (Just (ECast dUnitCon (CoSym (CoFamily n7 n1 [dUnit, dBool] [dUnit, dBool]))))
    forgedSkipMod <- expectRight (stampOhsAbiHashes downMod{ohsBindings = [forgedSkipBind], ohsKernelChecked = True}) "stamp forgedSkipRepeat"
    expectLeftWith "verification failed in Test.V21Down" (checkLinkedOhs False False False [upRT] forgedSkipMod) "skipping closed Repeat branch must fail in GHC-free reader"
    -- 7. Overlapping open Repeat and out-of-scope Repeat rejected by wfSig in GHC-free reader.
    let overlapRepeatMod0 =
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef
                (DKTyCon "Test.BadOverlap" "BadOpen" [])
                ( MkFamilyDecl
                    [kType, kType]
                    OpenEquations
                    [ MkFamilyRule [kType] [Capture, Repeat n0] (TVar n0)
                    , MkFamilyRule [] [Constructor n0 [], Constructor n1 []] (TCon n0)
                    ]
                )
            ]
    overlapRepeatMod <- mkMod "Test.BadOverlap" [] overlapRepeatMod0 [] []
    expectLeftWith "the kernel rejects the signature" (checkLinkedOhs False False False [] overlapRepeatMod) "overlapping open Repeat family must fail wfSig in GHC-free reader"
    let oobRepeatMod0 =
            [ mkDef unitKey unitDecl
            , mkDef
                (DKTyCon "Test.BadOob" "BadOob" [])
                (MkFamilyDecl [kType, kType] ClosedEquations [MkFamilyRule [kType] [Capture, Repeat n5] (TVar n0)])
            ]
    oobRepeatMod <- mkMod "Test.BadOob" [] oobRepeatMod0 [] []
    expectLeftWith "the kernel rejects the signature" (checkLinkedOhs False False False [] oobRepeatMod) "out-of-scope Repeat must fail wfSig in GHC-free reader"
    putStrLn "PASS TestOhsLink: v21 ParamPat (all 9 ctors) + Repeat round-trip, non-prefix remapping, bundling, and 8 adversarial controls"

-- | Exercise Constraint-returning and index-valued RegisteredNeutral families with Cast/RegistryCo rows.
testRegisteredNeutralExtendedV21 :: IO ()
testRegisteredNeutralExtendedV21 = do
    let n3 = Succ n2
        n4 = Succ n3
        n5 = Succ n4
        n6 = Succ n5
        n7 = Succ n6
        n8 = Succ n7
        n9 = Succ n8
        n10 = Succ n9
        builtin = R.NameKey R.DataName "ghc-internal" "GHC.Internal.Types"
        matchable = R.Head (builtin "Matchable") []
        unmatchable = R.Head (builtin "Unmatchable") []
        many = R.Head (builtin "Many") []
        funT a b = R.Fun R.TypeToType matchable many a b
        funU a b = R.Fun R.TypeToType unmatchable many a b
        forAllInf a b = R.Forall R.InferredProgrammatic matchable a b
        unitId = "test-cat-0.2"
        famMod = "Test.CatExt"
        mkRegEntry dk reg = DeclRegistered dk reg zeroFingerprint
        mkForallKs [] body = body
        mkForallKs (k : ks) body = TAll ModeP uFlag k (mkForallKs ks body)
        mkTLamKs [] body = body
        mkTLamKs (k : ks) body = ETLam ModeP k (mkTLamKs ks body)
        -- 1. Constraint-returning CatObj :: forall {obj} {hom :: obj -> obj -> Type}. obj -> Constraint.
        catObjName = R.NameKey R.TypeName unitId famMod "CatObj"
        catObjKey = DKRegisteredFamily unitId famMod "CatObj"
        catObjKind =
            forAllInf R.Lifted
                $ forAllInf (funT (R.Bound 0) (funT (R.Bound 0) R.Lifted))
                $ funT (R.Bound 1) R.Constraint
        haskHead = R.NameKey R.TypeName unitId famMod "HaskCat"
        unitCName = R.NameKey R.TypeName unitId famMod "UnitC"
        catObjRow =
            R.Row
                (R.NameKey R.TypeName unitId famMod "D:R:CatObjHask")
                [R.Capture R.Nominal R.Lifted]
                [R.Lifted, R.Head haskHead [], R.Bound 0]
                (R.Head unitCName [])
        catObjReg = R.Registry catObjName R.Open catObjKind (replicate 3 R.Nominal) [catObjRow]
        -- 2. Index-valued FObj :: forall {objC} {objD}. Type -> objC -> objD (2 Funs after 2 Foralls).
        fObjName = R.NameKey R.TypeName unitId famMod "FObj"
        fObjKey = DKRegisteredFamily unitId famMod "FObj"
        fObjKind =
            forAllInf R.Lifted
                $ forAllInf R.Lifted
                $ funT R.Lifted
                $ funT (R.Bound 1) (R.Bound 0)
        idFHead = R.NameKey R.TypeName unitId famMod "IdF"
        fObjRow =
            R.Row
                (R.NameKey R.TypeName unitId famMod "D:R:FObjIdF")
                [R.Capture R.Nominal R.Lifted, R.Capture R.Nominal (R.Bound 0)]
                [R.Bound 1, R.Bound 1, R.Head idFHead [], R.Bound 0]
                (R.Bound 0)
        fObjReg = R.Registry fObjName R.Open fObjKind (replicate 4 R.Nominal) [fObjRow]
        -- 3. Index-valued NtOp :: Type -> forall {f :: Type -> Type} {g :: Type -> Type} {a}. f a -> g a (Fun BEFORE Foralls).
        ntOpName = R.NameKey R.TypeName unitId famMod "NtOp"
        ntOpKey = DKRegisteredFamily unitId famMod "NtOp"
        ntOpKind =
            funT R.Lifted
                $ forAllInf (funT R.Lifted R.Lifted)
                $ forAllInf (funT R.Lifted R.Lifted)
                $ forAllInf R.Lifted
                $ funU (R.App (R.Bound 2) (R.Bound 0)) (R.App (R.Bound 1) (R.Bound 0))
        ntOpRow =
            R.Row
                (R.NameKey R.TypeName unitId famMod "D:R:NtOpId")
                [ R.Capture R.Nominal (funT R.Lifted R.Lifted)
                , R.Capture R.Nominal R.Lifted
                , R.Capture R.Nominal (R.App (R.Bound 1) (R.Bound 0))
                ]
                [R.Head idFHead [], R.Bound 2, R.Bound 2, R.Bound 1, R.Bound 0]
                (R.Bound 0)
        ntOpReg = R.Registry ntOpName R.Open ntOpKind (replicate 5 R.Nominal) [ntOpRow]
        -- 4. Index-valued FMap referencing FObj in its result type and carrying a Cast/RegistryCo row.
        fMapName = R.NameKey R.TypeName unitId famMod "FMap"
        fMapKey = DKRegisteredFamily unitId famMod "FMap"
        fMapKind =
            forAllInf R.Lifted
                $ forAllInf R.Lifted
                $ forAllInf R.Lifted
                $ forAllInf (funT (R.Bound 2) (funT (R.Bound 2) R.Lifted))
                $ forAllInf (funT (R.Bound 2) (funT (R.Bound 2) R.Lifted))
                $ forAllInf (R.Bound 4)
                $ forAllInf (R.Bound 5)
                $ funU
                    (R.App (R.App (R.Bound 3) (R.Bound 1)) (R.Bound 0))
                    ( R.App
                        (R.App (R.Bound 2) (R.Head fObjName [R.Bound 6, R.Bound 5, R.Bound 4, R.Bound 1]))
                        (R.Head fObjName [R.Bound 6, R.Bound 5, R.Bound 4, R.Bound 0])
                    )
        fObjAxName = R.NameKey R.TypeName unitId famMod "D:R:FObjIdF"
        fMapRowCo =
            R.CoApp
                ( R.CoApp
                    (R.CoRefl (R.Bound 3))
                    (R.CoSym (R.CoAxiom (R.AxiomUnbranched fObjAxName) [R.CoRefl (R.Bound 4), R.CoRefl (R.Bound 2)]))
                )
                (R.CoSym (R.CoAxiom (R.AxiomUnbranched fObjAxName) [R.CoRefl (R.Bound 4), R.CoRefl (R.Bound 1)]))
        fMapRow =
            R.Row
                (R.NameKey R.TypeName unitId famMod "D:R:FMapIdF")
                [ R.Capture R.Nominal R.Lifted
                , R.Capture R.Nominal (funT (R.Bound 0) (funT (R.Bound 0) R.Lifted))
                , R.Capture R.Nominal (R.Bound 1)
                , R.Capture R.Nominal (R.Bound 2)
                , R.Capture R.Nominal (R.App (R.App (R.Bound 2) (R.Bound 1)) (R.Bound 0))
                ]
                [R.Bound 4, R.Bound 4, R.Head idFHead [], R.Bound 3, R.Bound 3, R.Bound 2, R.Bound 1, R.Bound 0]
                (R.Cast (R.Bound 0) fMapRowCo)
        fMapReg = R.Registry fMapName R.Open fMapKind (replicate 8 R.Nominal) [fMapRow]
        refs =
            Map.fromList
                [ (catObjName, catObjReg)
                , (fObjName, fObjReg)
                , (ntOpName, ntOpReg)
                , (fMapName, fMapReg)
                ]
    -- Validate all four registries and verify exact lowered result types (including Fun-before-Forall cutoff!).
    valCatObj <- expectRight (validateRegisteredRegistry defaultHeaderPrimitives catObjReg) "validate CatObj registry"
    expect (registeredResult valCatObj == RegLiftedResult) "CatObj must lower to RegLiftedResult"
    valFObj <- expectRight (validateRegisteredRegistry defaultHeaderPrimitives fObjReg) "validate FObj registry"
    case registeredResult valFObj of
        RegIdxResult resR -> do
            resTy <- expectRight (lowerResultType defaultHeaderPrimitives (\k -> Left (show k)) resR) "lower FObj result"
            expect (resTy == TVar n2) "FObj result must shift objD past both anonymous arrows to TVar 2"
        other -> fail ("expected RegIdxResult for FObj, got " ++ show other)
    valNtOp <- expectRight (validateRegisteredRegistry defaultHeaderPrimitives ntOpReg) "validate NtOp registry"
    case registeredResult valNtOp of
        RegIdxResult resR -> do
            resTy <- expectRight (lowerResultType defaultHeaderPrimitives (\k -> Left (show k)) resR) "lower NtOp result"
            expect (resTy == TApp (TVar n2) (TVar n1)) "NtOp result must not over-shift across leading Fun before Foralls"
        other -> fail ("expected RegIdxResult for NtOp, got " ++ show other)
    valFMap <- expectRight (validateRegisteredRegistry defaultHeaderPrimitives fMapReg) "validate FMap registry"
    let catObjParams = registeredParameters valCatObj
        fMapParams = registeredParameters valFMap
        -- Build binding catObjId :: forall obj hom a. CatObj obj hom a -> CatObj obj hom a.
        catObjIdAt dCat =
            let ty =
                    mkForallKs catObjParams $
                        tArrLifted ModeP uFlag TMultMany (TFam dCat [TVar n2, TVar n1, TVar n0]) (TFam dCat [TVar n2, TVar n1, TVar n0])
                body =
                    mkTLamKs catObjParams $
                        ELam ModeP TMultMany (TFam dCat [TVar n2, TVar n1, TVar n0]) (EVar n0)
             in mkBind "Test.CatUser" "catObjId" OhsVerified (Just ty) (Just body)
        -- Build binding fMapCong proving CoFamilyCong on MkIdxFamilyDecl RegisteredNeutral FMap (referencing FObj).
        fMapCongAt dFMap dFObj =
            let homAB = TApp (TApp (TVar n3) (TVar n1)) (TVar n0)
                homAB1 = TApp (TApp (TVar n4) (TVar n2)) (TVar n1)
                homAB2 = TApp (TApp (TVar n5) (TVar n3)) (TVar n2)
                ks9 = take 7 fMapParams ++ [kVal homAB, kVal homAB1]
                fmapApp1 x = TFam dFMap [TVar n9, TVar n8, TVar n7, TVar n6, TVar n5, TVar n4, TVar n3, x]
                fmapRes =
                    TApp
                        (TApp (TVar n5) (TFam dFObj [TVar n9, TVar n8, TVar n7, TVar n4]))
                        (TFam dFObj [TVar n9, TVar n8, TVar n7, TVar n3])
                ty =
                    mkForallKs ks9
                        $ TCoArr (kVal homAB2) (kVal homAB2) (TVar n1) (TVar n0)
                        $ tArrLifted ModeP uFlag TMultMany (TCoArr (kVal fmapRes) (kVal fmapRes) (fmapApp1 (TVar n2)) (fmapApp1 (TVar n1)) (TVar n10)) (TVar n9)
                congCo =
                    CoFamilyCong
                        dFMap
                        [ CoRefl (TVar n10)
                        , CoRefl (TVar n9)
                        , CoRefl (TVar n8)
                        , CoRefl (TVar n7)
                        , CoRefl (TVar n6)
                        , CoRefl (TVar n5)
                        , CoRefl (TVar n4)
                        , CoVar n1
                        ]
                body =
                    mkTLamKs ks9
                        $ ECoLam (TVar n1) (TVar n0)
                        $ ELam ModeP TMultMany (TCoArr (kVal fmapRes) (kVal fmapRes) (fmapApp1 (TVar n2)) (fmapApp1 (TVar n1)) (TVar n10))
                        $ ECoApp (EVar n0) congCo
             in mkBind "Test.CatUser" "fMapCong" OhsVerified (Just ty) (Just body)
    -- 1. Single-module out-of-order table (FMap at 0, CatObj at 1, FObj at 2, NtOp at 3) round-trips and verifies.
    sameMod <-
        mkMod
            "Test.CatUser"
            []
            [mkRegEntry fMapKey fMapReg, mkRegEntry catObjKey catObjReg, mkRegEntry fObjKey fObjReg, mkRegEntry ntOpKey ntOpReg]
            []
            [catObjIdAt n1, fMapCongAt n0 n2]
    sameBytes <- expectRight (encodeOhs sameMod) "encode extended RegisteredNeutral module"
    sameRT <- expectRight (decodeOhs sameBytes) "decode extended RegisteredNeutral module"
    expect (sameRT == sameMod) "extended RegisteredNeutral round-trip mismatch"
    (linkedSame, _) <- expectRight (checkLinkedOhsWithRefs refs True False True [] sameRT) "verify extended RegisteredNeutral module"
    -- 2. Cross-module non-prefix remapping: upstream defines Extra + FObj + CatObj; downstream imports FObj and defines FMap.
    let extraKey = DKTyCon "Test.CatUp" "Extra" []
    upMod <-
        mkMod
            "Test.CatUp"
            []
            [mkDef extraKey (MkDecl [] [MkCon []]), mkRegEntry fObjKey fObjReg, mkRegEntry catObjKey catObjReg]
            []
            []
    impFObj <- declImportFrom upMod fObjKey
    impCatObj <- declImportFrom upMod catObjKey
    downMod <-
        mkMod
            "Test.CatUser"
            ["Test.CatUp"]
            [mkRegEntry fMapKey fMapReg, impFObj, impCatObj]
            []
            [catObjIdAt n2, fMapCongAt n0 n1]
    (linkedDown, _) <- expectRight (checkLinkedOhsWithRefs refs True False True [upMod] downMod) "verify cross-module FMap -> imported FObj with non-prefix remapping"
    -- 3. Standalone bundling of fMapCong alone transitively pulls FObj (and drops unused CatObj/Extra) and re-verifies with refs.
    bundledFMap <- expectRight (bundleLinkedOhs True ["fMapCong"] linkedDown) "bundle fMapCong"
    let bundledKeys = map declEntryKey (ohsDecls bundledFMap)
    expect (fObjKey `elem` bundledKeys && fMapKey `elem` bundledKeys) "bundle must keep both FMap and its result-type dependency FObj"
    expect (not (catObjKey `elem` bundledKeys || extraKey `elem` bundledKeys)) "bundle must tree-shake unused CatObj and Extra"
    bundledBytes <- expectRight (encodeOhs bundledFMap) "encode bundled fMapCong"
    bundledRT <- expectRight (decodeOhs bundledBytes) "decode bundled fMapCong"
    _ <- expectRight (checkLinkedOhsWithRefs refs True False True [] bundledRT) "bundled fMapCong must verify with refs"
    expectLeftWith "missing canonical registry reference" (checkLinkedOhs False False False [] bundledRT) "bundled fMapCong must fail without refs"
    -- 4. ABI hash invalidation: mutating FObj upstream invalidates FMap's ABI hash!
    let R.Row _ fObjCaps fObjLhs fObjRhs = fObjRow
        altFObjRow = R.Row (R.NameKey R.TypeName unitId famMod "D:R:FObjIdFAlt") fObjCaps fObjLhs fObjRhs
        altFObjReg = fObjReg{R.registryRows = [altFObjRow]}
    altUpMod <-
        mkMod
            "Test.CatUp"
            []
            [mkDef extraKey (MkDecl [] [MkCon []]), mkRegEntry fObjKey altFObjReg, mkRegEntry catObjKey catObjReg]
            []
            []
    hashesOrig <- expectRight (computeDeclAbiHashes (ohsDecls sameMod)) "compute original ABI hashes"
    hashesAlt <-
        expectRight
            ( computeDeclAbiHashes
                [mkRegEntry fMapKey fMapReg, mkRegEntry catObjKey catObjReg, mkRegEntry fObjKey altFObjReg, mkRegEntry ntOpKey ntOpReg]
            )
            "compute mutated-FObj ABI hashes"
    expect (hashesOrig IntMap.! 0 /= hashesAlt IntMap.! 0) "mutating FObj must transitively change FMap's ABI hash"
    let refsAltFObj = Map.insert fObjName altFObjReg refs
    expectLeftWith "ABI hash mismatch" (checkLinkedOhsWithRefs refsAltFObj False False False [altUpMod] downMod) "mutated upstream FObj must fail ABI hash check"
    -- 5. Cast / RegistryCo structural code sensitivity and scope/index adversarial controls.
    let fMapNoSymCo =
            R.CoApp
                ( R.CoApp
                    (R.CoRefl (R.Bound 3))
                    (R.CoAxiom (R.AxiomUnbranched fObjAxName) [R.CoRefl (R.Bound 4), R.CoRefl (R.Bound 2)])
                )
                (R.CoSym (R.CoAxiom (R.AxiomUnbranched fObjAxName) [R.CoRefl (R.Bound 4), R.CoRefl (R.Bound 1)]))
        R.Row fMapRowNm fMapRowCaps fMapRowLhs _ = fMapRow
        fMapTamperedCoReg = fMapReg{R.registryRows = [R.Row fMapRowNm fMapRowCaps fMapRowLhs (R.Cast (R.Bound 0) fMapNoSymCo)]}
    (_, codeOrig) <- expectRight (registryCode fMapReg) "registryCode original FMap"
    (_, codeTampered) <- expectRight (registryCode fMapTamperedCoReg) "registryCode tampered-coercion FMap"
    expect (codeOrig /= codeTampered) "dropping CoSym inside Cast row must change registryCode"
    tamperedCoMod <-
        mkMod
            "Test.TamperCo"
            []
            [mkRegEntry fMapKey fMapTamperedCoReg, mkRegEntry fObjKey fObjReg]
            []
            []
    expectLeftWith "canonical registry mismatch" (checkLinkedOhsWithRefs refs False False False [] tamperedCoMod) "tampered row coercion must fail canonical check"
    let badCoVarReg = fMapReg{R.registryRows = [R.Row fMapRowNm fMapRowCaps fMapRowLhs (R.Cast (R.Bound 0) (R.CoVar 99))]}
        badNegBrReg = fMapReg{R.registryRows = [R.Row fMapRowNm fMapRowCaps fMapRowLhs (R.Cast (R.Bound 0) (R.CoAxiom (R.AxiomBranched fObjAxName (-1)) []))]}
        badNegSelReg = fMapReg{R.registryRows = [R.Row fMapRowNm fMapRowCaps fMapRowLhs (R.Cast (R.Bound 0) (R.CoSel (R.SelectTyCon (-1) R.Nominal) (R.CoRefl (R.Bound 0))))]}
        badHigherKindReg = catObjReg{R.registryKind = forAllInf R.Lifted $ forAllInf (funT (R.Bound 0) (funT (R.Bound 0) R.Lifted)) $ funT (R.Bound 1) (funT R.Lifted R.Lifted)}
    expectLeftWith "out-of-scope coercion variable" (R.validateRegistry badCoVarReg) "out-of-scope CoVar inside Cast must fail validateRegistry"
    expectLeftWith "negative coercion axiom branch index" (R.validateRegistry badNegBrReg) "negative AxiomBranched index must fail validateRegistry"
    expectLeftWith "negative coercion selector index" (R.validateRegistry badNegSelReg) "negative SelectTyCon index must fail validateRegistry"
    expectLeftWith "family header mismatch" (R.validateRegistry badHigherKindReg) "arity-0 Type -> Type header must fail validateRegistry"
    -- 6. Missing result head, wrong unit result head, self-cycle, and mutual cycle must fail closed.
    expectLeftWith "missing declaration for registered family result head" (computeDeclAbiHashes [mkRegEntry fMapKey fMapReg]) "FMap without FObj in decl table must fail"
    let foreignFObjKey = DKRegisteredFamily "foreign-unit-9.9" famMod "FObj"
        foreignFObjReg = fObjReg{R.registryName = R.NameKey R.TypeName "foreign-unit-9.9" famMod "FObj"}
    expectLeftWith
        "registered family unit mismatch"
        (computeDeclAbiHashes [mkRegEntry fMapKey fMapReg, mkRegEntry foreignFObjKey foreignFObjReg])
        "FMap with wrong-unit FObj must fail unit check"
    let selfCycleReg =
            R.Registry
                fObjName
                R.Open
                (forAllInf R.Lifted $ forAllInf R.Lifted $ funT R.Lifted $ funT (R.Bound 1) (R.Head fObjName [R.Bound 1, R.Bound 0, R.Bound 0, R.Bound 0]))
                (replicate 4 R.Nominal)
                [fObjRow]
    expectLeftWith "cannot reference itself" (computeDeclAbiHashes [mkRegEntry fObjKey selfCycleReg]) "self-referential DeclRegistered result must fail"
    let cycAName = R.NameKey R.TypeName unitId famMod "CycA"
        cycBName = R.NameKey R.TypeName unitId famMod "CycB"
        cycAKey = DKRegisteredFamily unitId famMod "CycA"
        cycBKey = DKRegisteredFamily unitId famMod "CycB"
        cycRow nm = R.Row (R.NameKey R.TypeName unitId famMod nm) [R.Capture R.Nominal R.Lifted] [R.Bound 0] (R.Bound 0)
        cycAReg = R.Registry cycAName R.Open (forAllInf R.Lifted (R.Head cycBName [R.Bound 0])) [R.Nominal] [cycRow "D:R:CycA"]
        cycBReg = R.Registry cycBName R.Open (forAllInf R.Lifted (R.Head cycAName [R.Bound 0])) [R.Nominal] [cycRow "D:R:CycB"]
    expectLeftWith "cyclic dependency through registered family" (computeDeclAbiHashes [mkRegEntry cycAKey cycAReg, mkRegEntry cycBKey cycBReg]) "mutual DeclRegistered result cycle must fail"
    -- 7. Kernel refuses attempted CoFamily reduction on registered MkIdxFamilyDecl and restamped body mutation.
    let badRedBind =
            let orig = fMapCongAt n0 n2
                homAB = TApp (TApp (TVar n3) (TVar n1)) (TVar n0)
                homAB1 = TApp (TApp (TVar n4) (TVar n2)) (TVar n1)
                ks9 = take 7 fMapParams ++ [kVal homAB, kVal homAB1]
                fmapApp1 x = TFam n0 [TVar n9, TVar n8, TVar n7, TVar n6, TVar n5, TVar n4, TVar n3, x]
                fmapRes =
                    TApp
                        (TApp (TVar n5) (TFam n2 [TVar n9, TVar n8, TVar n7, TVar n4]))
                        (TFam n2 [TVar n9, TVar n8, TVar n7, TVar n3])
                badBody =
                    mkTLamKs ks9
                        $ ECoLam (TVar n1) (TVar n0)
                        $ ELam ModeP TMultMany (TCoArr (kVal fmapRes) (kVal fmapRes) (fmapApp1 (TVar n2)) (fmapApp1 (TVar n1)) (TVar n10))
                        $ ECoApp (EVar n0) (CoFamily n0 n0 [] [])
             in orig{ohbBody = Just badBody}
    badRedMod <-
        expectRight
            (stampOhsAbiHashes sameRT{ohsBindings = [catObjIdAt n1, badRedBind], ohsKernelChecked = True})
            "restamp CoFamily reduction on registered MkIdxFamilyDecl"
    expectLeftWith "verification failed in Test.CatUser" (checkLinkedOhsWithRefs refs False False False [] badRedMod) "kernel must reject CoFamily reduction on registered MkIdxFamilyDecl"
    let _ = linkedSame
    putStrLn "PASS TestOhsLink: v21 extended RegisteredNeutral (Constraint + MkIdxFamilyDecl + Cast/RegistryCo + bundling + 12 adversarial controls)"

-- | Exercise v22 PromotedGadt round-trip, non-prefix remapping, bundling, and adversarial controls.
testPromotedGadtV22 :: IO ()
testPromotedGadtV22 = do
    let n3 = Succ n2
        n4 = Succ n3
        n5 = Succ n4
        n6 = Succ n5
        n7 = Succ n6
        n8 = Succ n7
        n9 = Succ n8
        unitKey = DKTyCon "Test.V22Up" "Unit" []
        boolKey = DKTyCon "Test.V22Up" "Bool" []
        maybeKey = DKTyCon "Test.V22Up" "Maybe" []
        homKey = DKTyCon "Test.V22Up" "Hom" []
        evalKey = DKTyCon "Test.V22Up" "EvalHom" []
        openKey = DKTyCon "Test.V22Up" "OpenMixed" []
        extraKey = DKTyCon "Test.V22Down" "Extra" []
        unitDecl = MkDecl [] [MkCon []]
        boolDecl = MkDecl [] [MkCon [], MkCon []]
        maybeDecl = MkDecl [kType] [MkCon [], MkCon [SField TMultMany (TVar n0)]]
        homDeclAt dMaybe =
            let maybeTy a = tConApp dMaybe [a]
                homTy dHom a b = tConApp dHom [a, b]
                dHom = Succ dMaybe
             in MkDecl
                    [kType, kType]
                    [ MkCon [SEq kType kType (MkEqn (TVar n0) (TVar n1))]
                    , MkCon
                        [ SEx kType
                        , SField TMultMany (homTy dHom (TVar n0) (TVar n1))
                        , SField TMultMany (homTy dHom (TVar n3) (TVar n1))
                        ]
                    , MkCon
                        [ SEx kType
                        , SEx kType
                        , SEq kType kType (MkEqn (TVar n3) (maybeTy (TVar n1)))
                        , SEq kType kType (MkEqn (TVar n3) (maybeTy (TVar n1)))
                        , SField TMultMany (homTy dHom (TVar n3) (TVar n2))
                        ]
                    , MkCon [SField TMultMany (TVar n0)]
                    ]
        evalDeclAt dMaybe dHom dEval =
            let homTy a b = tConApp dHom [a, b]
                nothingVal a = TPro dMaybe n0 [a] []
             in MkIdxFamilyDecl
                    [kType, kType, kVal (homTy (TVar n1) (TVar n0)), kVal (TVar n2)]
                    (TVar n2)
                    ClosedEquations
                    [ MkFamilyRule
                        [kType, kVal (TVar n0)]
                        [Capture, Repeat n1, PromotedGadt dHom n0 [PVar n1, PVar n1] [GSlotEq (PVar n1)], Capture]
                        (TVar n0)
                    , MkFamilyRule
                        [kType, kType, kType, kVal (homTy (TVar n0) (TVar n1)), kVal (homTy (TVar n3) (TVar n1)), kVal (TVar n4)]
                        [Capture, Capture, PromotedGadt dHom n1 [PVar n5, PVar n4] [GSlotEx ExTagTy Capture, GSlotField Capture, GSlotField Capture], Capture]
                        (TFam dEval [TVar n3, TVar n4, TVar n2, TFam dEval [TVar n5, TVar n3, TVar n1, TVar n0]])
                    , MkFamilyRule
                        [kType, kType, kVal (homTy (TVar n1) (TVar n0))]
                        [ Constructor dMaybe [Capture]
                        , Constructor dMaybe [Capture]
                        , PromotedGadt
                            dHom
                            n2
                            [PCon dMaybe [PVar n2], PCon dMaybe [PVar n1]]
                            [ GSlotEx ExTagTy (Repeat n2)
                            , GSlotEx ExTagTy (Repeat n1)
                            , GSlotEq (PCon dMaybe [PVar n2])
                            , GSlotEq (PCon dMaybe [PVar n1])
                            , GSlotField Capture
                            ]
                        , Promoted dMaybe n0 [PVar n2] []
                        ]
                        (nothingVal (TVar n1))
                    , MkFamilyRule
                        [kType, kType, kVal (TVar n0), kVal (TVar n2)]
                        [Capture, Capture, Promoted dHom n3 [PVar n3, PVar n2] [Capture], Capture]
                        (TVar n1)
                    ]
        openDeclAt dUnit dBool dHom =
            MkFamilyDecl
                [kType, kType, kVal (tConApp dHom [TVar n1, TVar n0])]
                OpenEquations
                [ MkFamilyRule [kType] [Capture, Repeat n0, PromotedGadt dHom n0 [PVar n0, PVar n0] [GSlotEq (PVar n0)]] (TCon dUnit)
                , MkFamilyRule [kType, kType, kVal (TVar n0)] [Capture, Capture, Promoted dHom n3 [PVar n2, PVar n1] [Capture]] (TCon dBool)
                ]
        upDecls =
            [ mkDef unitKey unitDecl -- 0
            , mkDef boolKey boolDecl -- 1
            , mkDef maybeKey maybeDecl -- 2
            , mkDef homKey (homDeclAt n2) -- 3
            , mkDef evalKey (evalDeclAt n2 n3 n4) -- 4
            , mkDef openKey (openDeclAt n0 n1 n3) -- 5
            ]
    upMod <- mkMod "Test.V22Up" [] upDecls [] []
    -- 1. v22 wire round-trip and inspectOhsBytes.
    upBytes <- expectRight (encodeOhs upMod) "encode v22 PromotedGadt upstream"
    upStats <- expectRight (inspectOhsBytes upBytes) "inspect v22 PromotedGadt bytes"
    expect (stVersion upStats == ohsVersion) "inspect must report current ohsVersion"
    upRT <- expectRight (decodeOhs upBytes) "decode v22 PromotedGadt upstream"
    expect (upRT == upMod) "v22 PromotedGadt upstream round-trip mismatch"
    -- 2. Cross-module non-prefix remapping (Extra at 0 shifts every upstream decl by +1).
    let impOf k = declImportFrom upRT k
    downDecls <-
        sequence
            [ pure (mkDef extraKey unitDecl) -- 0
            , impOf unitKey -- 1
            , impOf boolKey -- 2
            , impOf maybeKey -- 3
            , impOf homKey -- 4
            , impOf evalKey -- 5
            , impOf openKey -- 6
            ]
    let dUnit = TCon n1
        dBool = TCon n2
        dUnitCon = ECon n1 n0 [] [] [] [] []
        dTrueCon = ECon n2 n0 [] [] [] [] []
        dUnitVal = TPro n1 n0 [] []
        dTrueVal = TPro n2 n0 [] []
        dMaybeTy a = tConApp n3 [a]
        dNothingVal a = TPro n3 n0 [a] []
        dHomId a = TTm (ECon n4 n0 [a, a] [TagCo] [] [RANom (CoRefl a)] [])
        dHomConst a b y = TPro n4 n3 [a, b] [y]
        dHomMapMaybe x y m =
            TTm
                ( ECon
                    n4
                    n2
                    [dMaybeTy x, dMaybeTy y]
                    [TagTy, TagTy, TagCo, TagCo, TagTm]
                    [x, y]
                    [RANom (CoRefl (dMaybeTy x)), RANom (CoRefl (dMaybeTy y))]
                    [unreflect m]
                )
        dIdUnit = dHomId dUnit
        dConstUB = dHomConst dUnit dBool dTrueVal
        dMapUB = dHomMapMaybe dUnit dBool dConstUB
        -- Use EvalHom branch 0 (HomId), branch 2 (HomMapMaybe), branch 3 (HomConst), and OpenMixed (branch 0 + 1).
        useIdBind =
            mkBind
                "Test.V22Down"
                "useId"
                OhsVerified
                (Just (TCoArr (kVal dUnit) (kVal dUnit) (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal]) dUnitVal dUnit))
                (Just (ECoLam (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal]) dUnitVal dUnitCon))
        useIdProof =
            mkBind
                "Test.V22Down"
                "useIdProof"
                OhsVerified
                (Just (TCoArr (kVal dUnit) (kVal dUnit) (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal]) (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal]) dUnit))
                ( Just
                    ( ECoLam
                        (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal])
                        (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal])
                        (ECoApp (ECoLam (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal]) dUnitVal dUnitCon) (CoFamily n5 n0 [dUnit, dUnitVal] [dUnit, dUnit, dIdUnit, dUnitVal]))
                    )
                )
        useMapBind =
            mkBind
                "Test.V22Down"
                "useMapMaybe"
                OhsVerified
                (Just dUnit)
                ( Just
                    ( ECoApp
                        (ECoLam (TFam n5 [dMaybeTy dUnit, dMaybeTy dBool, dMapUB, dNothingVal dUnit]) (dNothingVal dBool) dUnitCon)
                        (CoFamily n5 n2 [dUnit, dBool, dConstUB] [dMaybeTy dUnit, dMaybeTy dBool, dMapUB, dNothingVal dUnit])
                    )
                )
        useConstBind =
            mkBind
                "Test.V22Down"
                "useConst"
                OhsVerified
                (Just dBool)
                ( Just
                    ( ECoApp
                        (ECoLam (TFam n5 [dUnit, dBool, dConstUB, dUnitVal]) dTrueVal dTrueCon)
                        (CoFamily n5 n3 [dUnit, dBool, dTrueVal, dUnitVal] [dUnit, dBool, dConstUB, dUnitVal])
                    )
                )
        useOpenBind =
            mkBind
                "Test.V22Down"
                "useOpen"
                OhsVerified
                (Just (TFam n6 [dUnit, dUnit, dIdUnit]))
                (Just (ECast dUnitCon (CoSym (CoFamily n6 n0 [dUnit] [dUnit, dUnit, dIdUnit]))))
        useOpenConstBind =
            mkBind
                "Test.V22Down"
                "useOpenConst"
                OhsVerified
                (Just (TFam n6 [dUnit, dBool, dConstUB]))
                (Just (ECast dTrueCon (CoSym (CoFamily n6 n1 [dUnit, dBool, dTrueVal] [dUnit, dBool, dConstUB]))))
    downMod <- mkMod "Test.V22Down" ["Test.V22Up"] downDecls [] [useIdBind, useIdProof, useMapBind, useConstBind, useOpenBind, useOpenConstBind]
    (linkedDown, _) <- expectRight (checkLinkedOhs True False True [upRT] downMod) "verify non-prefix remapped v22 PromotedGadt module"
    -- 3. Standalone bundling + tree-shaking preserves PromotedGadt.
    bundled <- expectRight (bundleLinkedOhs True ["useIdProof", "useMapMaybe", "useConst", "useOpen", "useOpenConst"] linkedDown) "bundle v22 PromotedGadt module"
    bundledBytes <- expectRight (encodeOhs bundled) "encode bundled v22 PromotedGadt"
    bundledRT <- expectRight (decodeOhs bundledBytes) "decode bundled v22 PromotedGadt"
    _ <- expectRight (checkLinkedOhs False False False [] bundledRT) "verify bundled v22 PromotedGadt standalone"
    -- 4. Surface .dhs renderer explicitly rejects PromotedGadt.
    gadtOnlyMod <-
        mkMod
            "Test.V22Dhs"
            []
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef maybeKey maybeDecl
            , mkDef homKey (homDeclAt n2)
            , mkDef
                (DKTyCon "Test.V22Dhs" "GadtOnly" [])
                ( MkFamilyDecl
                    [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                    ClosedEquations
                    [ MkFamilyRule
                        [kType, kType, kType, kVal (tConApp n3 [TVar n0, TVar n1]), kVal (tConApp n3 [TVar n3, TVar n1])]
                        [Capture, Capture, PromotedGadt n3 n1 [PVar n4, PVar n3] [GSlotEx ExTagTy Capture, GSlotField Capture, GSlotField Capture]]
                        (TCon n0)
                    ]
                )
            ]
            []
            []
    expectLeftWith "promoted GADT family patterns" (renderOhsToDhs Nothing gadtOnlyMod) ".dhs renderer must reject PromotedGadt"
    -- 5. Adversarial controls: tampered GSlotEq / ExSlotTag ABI hash mismatch.
    let badEqOpenDecl =
            MkFamilyDecl
                [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                OpenEquations
                [ MkFamilyRule [kType] [Capture, Repeat n0, PromotedGadt n3 n0 [PVar n0, PVar n0] [GSlotEq (PCon n0 [])]] (TCon n0)
                , MkFamilyRule [kType, kType, kVal (TVar n0)] [Capture, Capture, Promoted n3 n3 [PVar n2, PVar n1] [Capture]] (TCon n1)
                ]
    tamperedEqUp <-
        mkMod
            "Test.V22Up"
            []
            [ mkDef unitKey unitDecl
            , mkDef boolKey boolDecl
            , mkDef maybeKey maybeDecl
            , mkDef homKey (homDeclAt n2)
            , mkDef evalKey (evalDeclAt n2 n3 n4)
            , mkDef openKey badEqOpenDecl
            ]
            []
            []
    expectLeftWith "ABI hash mismatch" (checkLinkedOhs False False False [tamperedEqUp] downMod) "tampered GSlotEq must fail ABI hash check"
    -- 6. Restamped body mutations rejected by GHC-free reader.
    let forgedSkipBind =
            mkBind
                "Test.V22Down"
                "forgedSkipGadt"
                OhsVerified
                (Just dUnit)
                ( Just
                    ( ECoApp
                        (ECoLam (TFam n5 [dUnit, dUnit, dIdUnit, dUnitVal]) dUnitVal dUnitCon)
                        (CoFamily n5 n3 [dUnit, dUnit, dUnitVal, dUnitVal] [dUnit, dUnit, dIdUnit, dUnitVal])
                    )
                )
    forgedSkipMod <- expectRight (stampOhsAbiHashes downMod{ohsBindings = [forgedSkipBind], ohsKernelChecked = True}) "stamp forgedSkipGadt"
    expectLeftWith "verification failed in Test.V22Down" (checkLinkedOhs False False False [upRT] forgedSkipMod) "skipping PromotedGadt branch onto vanilla branch must fail in GHC-free reader"
    let forgedRepeatExBind =
            mkBind
                "Test.V22Down"
                "forgedRepeatEx"
                OhsVerified
                (Just dUnit)
                ( Just
                    ( ECoApp
                        (ECoLam (TFam n5 [dMaybeTy dUnit, dMaybeTy dBool, dMapUB, dNothingVal dUnit]) (dNothingVal dBool) dUnitCon)
                        (CoFamily n5 n2 [dBool, dBool, dHomConst dBool dBool dTrueVal] [dMaybeTy dUnit, dMaybeTy dBool, dMapUB, dNothingVal dUnit])
                    )
                )
    forgedRepeatExMod <- expectRight (stampOhsAbiHashes downMod{ohsBindings = [forgedRepeatExBind], ohsKernelChecked = True}) "stamp forgedRepeatEx"
    expectLeftWith "verification failed in Test.V22Down" (checkLinkedOhs False False False [upRT] forgedRepeatExMod) "mismatched Repeat existential in PromotedGadt must fail in GHC-free reader"
    -- 7. Malformed PromotedGadt signatures rejected by wfSig in GHC-free reader.
    let mkBadSigMod name badDecl =
            mkMod
                name
                []
                [ mkDef unitKey unitDecl
                , mkDef boolKey boolDecl
                , mkDef maybeKey maybeDecl
                , mkDef homKey (homDeclAt n2)
                , mkDef (DKTyCon name "Bad" []) badDecl
                ]
                []
                []
    vanillaAsGadt <-
        mkBadSigMod
            "Test.BadVanillaGadt"
            ( MkFamilyDecl
                [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                ClosedEquations
                [MkFamilyRule [kType, kType, kVal (TVar n0)] [Capture, Capture, PromotedGadt n3 n3 [PVar n2, PVar n1] [GSlotField Capture]] (TCon n0)]
            )
    expectLeftWith "the kernel rejects the signature" (checkLinkedOhs False False False [] vanillaAsGadt) "vanilla constructor via PromotedGadt must fail wfSig"
    wrongExTag <-
        mkBadSigMod
            "Test.BadExTag"
            ( MkFamilyDecl
                [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                ClosedEquations
                [ MkFamilyRule
                    [kType, kType, kType, kVal (tConApp n3 [TVar n0, TVar n1]), kVal (tConApp n3 [TVar n3, TVar n1])]
                    [Capture, Capture, PromotedGadt n3 n1 [PVar n4, PVar n3] [GSlotEx ExTagTyK Capture, GSlotField Capture, GSlotField Capture]]
                    (TCon n0)
                ]
            )
    expectLeftWith "the kernel rejects the signature" (checkLinkedOhs False False False [] wrongExTag) "wrong ExSlotTag must fail wfSig"
    wrongEqSlot <-
        mkBadSigMod
            "Test.BadEqSlot"
            ( MkFamilyDecl
                [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                ClosedEquations
                [MkFamilyRule [kType] [Capture, Repeat n0, PromotedGadt n3 n0 [PVar n0, PVar n0] [GSlotEq (PCon n0 [])]] (TCon n0)]
            )
    expectLeftWith "the kernel rejects the signature" (checkLinkedOhs False False False [] wrongEqSlot) "wrong GSlotEq must fail wfSig"
    oobRepeatEx <-
        mkBadSigMod
            "Test.BadOobEx"
            ( MkFamilyDecl
                [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                ClosedEquations
                [ MkFamilyRule
                    [kType, kType, kVal (tConApp n3 [TVar n1, TVar n0])]
                    [ Constructor n2 [Capture]
                    , Constructor n2 [Capture]
                    , PromotedGadt
                        n3
                        n2
                        [PCon n2 [PVar n2], PCon n2 [PVar n1]]
                        [GSlotEx ExTagTy (Repeat n9), GSlotEx ExTagTy (Repeat n1), GSlotEq (PCon n2 [PVar n2]), GSlotEq (PCon n2 [PVar n1]), GSlotField Capture]
                    ]
                    (TCon n0)
                ]
            )
    expectLeftWith "the kernel rejects the signature" (checkLinkedOhs False False False [] oobRepeatEx) "out-of-scope Repeat in GSlotEx must fail wfSig"
    let _ = (n7, n8)
    putStrLn "PASS TestOhsLink: v22 PromotedGadt round-trip, non-prefix remapping, bundling, and 7 adversarial controls"

-- | Exercise v23 polarized SubCov/SubContra and ECloseCo wire round-trip, .ohs <-> .dhs, and fail-closed controls.
testSizedPhase2V23 :: IO ()
testSizedPhase2V23 = do
    let n3 = Succ n2
        n4 = Succ n3
        kSizeFun = KFun (TTm (EMatch Matchable)) (kVal TSize) kType
        -- Decl 0: inductive SList (i :: Size) (a :: Type)
        slistDecl =
            MkDecl
                [kVal TSize, kType]
                [ MkCon []
                , MkCon
                    [ SEx (kVal TSize)
                    , SSizeOrd SizeLt SortSize (TVar n0) (TVar n2)
                    , SField TMultMany (TVar n1)
                    , SField TMultMany (tConApp n0 [TVar n1, TVar n2])
                    ]
                ]
        -- Decl 1: coinductive CoDelay (f :: Size -> Type) (s :: ExtSize) (a :: Type)
        coDelayDecl =
            MkCoDecl
                [kSizeFun, kVal TExtSize, kType]
                [ MkCon
                    [ SField TMultMany (TVar n0)
                    , SField TMultMany (TDelayed SortExtSize (TTm (EMatch Matchable)) (TVar n2) (TVar n3))
                    ]
                ]
        decls =
            [ mkDef (DKTyCon "V23SizedPhase2" "SList" []) slistDecl
            , mkDef (DKTyCon "V23SizedPhase2" "CoDelay" []) coDelayDecl
            ]
        -- widenSList :: forall (i :: Size) (j :: Size) (a :: Type). (i <=# j) => SList i a -> SList j a
        tyWidenSList =
            TAll ModeP uFlag (kVal TSize)
                $ TAll ModeP uFlag (kVal TSize)
                $ TAll ModeP uFlag kType
                $ TSizeArr (TSizeLe SortSize (TVar n2) (TVar n1))
                $ tArrLifted ModeP uFlag TMultMany (tConApp n0 [TVar n2, TVar n0]) (tConApp n0 [TVar n1, TVar n0])
        widenSListExpr =
            ETLam ModeP (kVal TSize)
                $ ETLam ModeP (kVal TSize)
                $ ETLam ModeP kType
                $ ESizeOrdLam (TSizeLe SortSize (TVar n2) (TVar n1))
                $ ELam ModeP TMultMany (tConApp n0 [TVar n3, TVar n1])
                $ ECoerceSize (EVar n0) (SubCov SortSize n0 [] [TVar n2] (TVar n4) (TVar n3) (SOrdVar n1))
        -- narrowCoDelay :: forall (f :: Size -> Type) (i :: ExtSize) (j :: ExtSize) (a :: Type). (i <=#E j) => CoDelay f j a -> CoDelay f i a
        tyNarrowCoDelay =
            TAll ModeP uFlag kSizeFun
                $ TAll ModeP uFlag (kVal TExtSize)
                $ TAll ModeP uFlag (kVal TExtSize)
                $ TAll ModeP uFlag kType
                $ TSizeArr (TSizeLe SortExtSize (TVar n2) (TVar n1))
                $ tArrLifted ModeP uFlag TMultMany (tConApp n1 [TVar n3, TVar n1, TVar n0]) (tConApp n1 [TVar n3, TVar n2, TVar n0])
        narrowCoDelayExpr =
            ETLam ModeP kSizeFun
                $ ETLam ModeP (kVal TExtSize)
                $ ETLam ModeP (kVal TExtSize)
                $ ETLam ModeP kType
                $ ESizeOrdLam (TSizeLe SortExtSize (TVar n2) (TVar n1))
                $ ELam ModeP TMultMany (tConApp n1 [TVar n4, TVar n2, TVar n1])
                $ ECoerceSize (EVar n0) (SubContra SortExtSize n1 [TVar (Succ n4)] [TVar n2] (TVar n3) (TVar n4) (SOrdVar n1))
        -- closeDelay :: forall (f :: Size -> Type). (forall (i :: Size). ExtDelayed (Fin i) f) -> ExtDelayed Infty f
        tyCloseDelay =
            TAll ModeP uFlag kSizeFun $
                tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TAll ModeP uFlag (kVal TSize) (TDelayed SortExtSize (TTm (EMatch Matchable)) (TSizeFin (TVar n0)) (TVar n1)))
                    (TDelayed SortExtSize (TTm (EMatch Matchable)) TSizeInfty (TVar n0))
        closeDelayExpr =
            ETLam ModeP kSizeFun
                $ ELam ModeP TMultMany (TAll ModeP uFlag (kVal TSize) (TDelayed SortExtSize (TTm (EMatch Matchable)) (TSizeFin (TVar n0)) (TVar n1)))
                $ ECloseCo (CCTDelay (TTm (EMatch Matchable)) (TVar n1)) (ETApp (EVar n1) (TVar n0))
        -- closeCoDelay :: forall (f :: Size -> Type) (a :: Type). (forall (i :: Size). CoDelay f (Fin i) a) -> CoDelay f Infty a
        coDelayTgt fVar aVar = CCTCon n1 [fVar] [aVar] [[CCSlotFresh, CCSlotClose (CCTDelay (TTm (EMatch Matchable)) fVar)]]
        tyCloseCoDelay =
            TAll ModeP uFlag kSizeFun
                $ TAll ModeP uFlag kType
                $ tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TAll ModeP uFlag (kVal TSize) (tConApp n1 [TVar n2, TSizeFin (TVar n0), TVar n1]))
                    (tConApp n1 [TVar n1, TSizeInfty, TVar n0])
        closeCoDelayExpr =
            ETLam ModeP kSizeFun
                $ ETLam ModeP kType
                $ ELam ModeP TMultMany (TAll ModeP uFlag (kVal TSize) (tConApp n1 [TVar n2, TSizeFin (TVar n0), TVar n1]))
                $ ECloseCo (coDelayTgt (TVar n2) (TVar n1)) (ETApp (EVar n1) (TVar n0))
        -- closeArrCoDelay :: forall (f :: Size -> Type) (a :: Type). (forall (i :: Size). a -> CoDelay f (Fin i) a) -> (a -> CoDelay f Infty a)
        tyCloseArrCoDelay =
            TAll ModeP uFlag kSizeFun
                $ TAll ModeP uFlag kType
                $ tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TAll ModeP uFlag (kVal TSize) (tArrLifted ModeP uFlag TMultMany (TVar n1) (tConApp n1 [TVar n2, TSizeFin (TVar n0), TVar n1])))
                    (tArrLifted ModeP uFlag TMultMany (TVar n0) (tConApp n1 [TVar n1, TSizeInfty, TVar n0]))
        closeArrCoDelayExpr =
            ETLam ModeP kSizeFun
                $ ETLam ModeP kType
                $ ELam
                    ModeP
                    TMultMany
                    (TAll ModeP uFlag (kVal TSize) (tArrLifted ModeP uFlag TMultMany (TVar n1) (tConApp n1 [TVar n2, TSizeFin (TVar n0), TVar n1])))
                    (ECloseCo (CCTArr ModeP uFlag TMultMany (TVar n1) (coDelayTgt (TVar n2) (TVar n1))) (ETApp (EVar n1) (TVar n0)))
    v23Mod <-
        mkMod
            "V23SizedPhase2"
            []
            decls
            []
            [ mkBind "V23SizedPhase2" "widenSList" OhsVerified (Just tyWidenSList) (Just widenSListExpr)
            , mkBind "V23SizedPhase2" "narrowCoDelay" OhsVerified (Just tyNarrowCoDelay) (Just narrowCoDelayExpr)
            , mkBind "V23SizedPhase2" "closeDelay" OhsVerified (Just tyCloseDelay) (Just closeDelayExpr)
            , mkBind "V23SizedPhase2" "closeCoDelay" OhsVerified (Just tyCloseCoDelay) (Just closeCoDelayExpr)
            , mkBind "V23SizedPhase2" "closeArrCoDelay" OhsVerified (Just tyCloseArrCoDelay) (Just closeArrCoDelayExpr)
            ]
    v23Bytes <- expectRight (encodeOhs v23Mod) "encode v23Mod"
    v23Stats <- expectRight (inspectOhsBytes v23Bytes) "inspect v23Mod bytes"
    expect (stVersion v23Stats == ohsVersion) "inspect must report current ohsVersion"
    let staleV23 = LBS.take 4 v23Bytes <> LBS.pack [0, 0, 0, 23] <> LBS.drop 8 v23Bytes
    expectLeftWith "unsupported .ohs version 23" (decodeOhs staleV23) "reject stale v23 header"
    v23Rt <- expectRight (decodeOhs v23Bytes) "decode v23Mod"
    expect (v23Rt == v23Mod) "v23Mod wire round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v23Rt) "v23Mod kernel check"
    -- Lossless .ohs -> .dhs -> parse -> elaborate -> kernel check round-trip.
    v23Dhs <- expectRight (renderOhsToDhs Nothing v23Rt) "v23 renderOhsToDhs"
    v23Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v23Dhs))) "v23 parseSurfaceFileBytes"
    v23FromDhs <- expectRight (surfaceFileToOhs "V23SizedPhase2" "" v23Parsed) "v23 surfaceFileToOhs"
    _ <- expectRight (checkLinkedOhs True True False [] v23FromDhs) "v23 lossless .ohs <-> .dhs kernel check"
    -- Negative controls: ill-polarized SubCov on coinductive CoDelay, SubContra on inductive SList, ECloseCo on inductive SList.
    let badCovCoDelayTy =
            TAll ModeP uFlag kSizeFun
                $ TAll ModeP uFlag (kVal TExtSize)
                $ TAll ModeP uFlag (kVal TExtSize)
                $ TAll ModeP uFlag kType
                $ TSizeArr (TSizeLe SortExtSize (TVar n2) (TVar n1))
                $ tArrLifted ModeP uFlag TMultMany (tConApp n1 [TVar n3, TVar n2, TVar n0]) (tConApp n1 [TVar n3, TVar n1, TVar n0])
        badCovCoDelayExpr =
            ETLam ModeP kSizeFun
                $ ETLam ModeP (kVal TExtSize)
                $ ETLam ModeP (kVal TExtSize)
                $ ETLam ModeP kType
                $ ESizeOrdLam (TSizeLe SortExtSize (TVar n2) (TVar n1))
                $ ELam ModeP TMultMany (tConApp n1 [TVar n4, TVar n3, TVar n1])
                $ ECoerceSize (EVar n0) (SubCov SortExtSize n1 [TVar (Succ n4)] [TVar n2] (TVar n4) (TVar n3) (SOrdVar n1))
        badContraSListTy =
            TAll ModeP uFlag (kVal TSize)
                $ TAll ModeP uFlag (kVal TSize)
                $ TAll ModeP uFlag kType
                $ TSizeArr (TSizeLe SortSize (TVar n2) (TVar n1))
                $ tArrLifted ModeP uFlag TMultMany (tConApp n0 [TVar n1, TVar n0]) (tConApp n0 [TVar n2, TVar n0])
        badContraSListExpr =
            ETLam ModeP (kVal TSize)
                $ ETLam ModeP (kVal TSize)
                $ ETLam ModeP kType
                $ ESizeOrdLam (TSizeLe SortSize (TVar n2) (TVar n1))
                $ ELam ModeP TMultMany (tConApp n0 [TVar n2, TVar n1])
                $ ECoerceSize (EVar n0) (SubContra SortSize n0 [] [TVar n2] (TVar n3) (TVar n4) (SOrdVar n1))
        badCloseSListTy =
            TAll ModeP uFlag kType $
                tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TAll ModeP uFlag (kVal TSize) (tConApp n0 [TSizeFin (TVar n0), TVar n1]))
                    (tConApp n0 [TSizeInfty, TVar n0])
        badCloseSListExpr =
            ETLam ModeP kType
                $ ELam ModeP TMultMany (TAll ModeP uFlag (kVal TSize) (tConApp n0 [TSizeFin (TVar n0), TVar n1]))
                $ ECloseCo (CCTCon n0 [] [TVar n1] [[], [CCSlotFresh, CCSlotFresh, CCSlotFresh, CCSlotFresh]]) (ETApp (EVar n1) (TVar n0))
    badCovMod <- mkMod "V23BadCov" [] decls [] [mkBind "V23BadCov" "bad" OhsVerified (Just badCovCoDelayTy) (Just badCovCoDelayExpr)]
    badContraMod <- mkMod "V23BadContra" [] decls [] [mkBind "V23BadContra" "bad" OhsVerified (Just badContraSListTy) (Just badContraSListExpr)]
    badCloseMod <- mkMod "V23BadClose" [] decls [] [mkBind "V23BadClose" "bad" OhsVerified (Just badCloseSListTy) (Just badCloseSListExpr)]
    expectLeftWith "verification failed in V23BadCov" (checkLinkedOhs True False False [] badCovMod{ohsKernelChecked = True}) "SubCov on coinductive CoDelay must fail"
    expectLeftWith "verification failed in V23BadContra" (checkLinkedOhs True False False [] badContraMod{ohsKernelChecked = True}) "SubContra on inductive SList must fail"
    expectLeftWith "verification failed in V23BadClose" (checkLinkedOhs True False False [] badCloseMod{ohsKernelChecked = True}) "ECloseCo on inductive SList must fail"
    putStrLn "PASS TestOhsLink: v23 SubCov/SubContra/ECloseCo round-trip, .ohs <-> .dhs, stale v23 rejection, and 3 adversarial controls"

-- | Exercise v24 KCoKind, explicit TCoArr/SEq endpoint kinds, TDelayed matchability flag, and stale v23 rejection.
testKCoKindV24 :: IO ()
testKCoKindV24 = do
    let n3 = Succ n2
        n4 = Succ n3
        -- Decl 0: Proxy (k :: Type) (a :: k)
        proxyDecl = MkDecl [kType, kVal (TVar n0)] [MkCon []]
        -- Decl 1: HeteroEq (k1 :: Type) (k2 :: Type) (a :: k1) (b :: k2) where HRefl :: (a ~@k1 @k2 b) => HeteroEq k1 k2 a b
        hEqDecl =
            MkDecl
                [kType, kType, kVal (TVar n1), kVal (TVar n1)]
                [MkCon [SEq (kVal (TVar n3)) (kVal (TVar n2)) (MkEqn (TVar n1) (TVar n0))]]
        decls =
            [ mkDef (DKTyCon "V24KCoKind" "Proxy" []) proxyDecl
            , mkDef (DKTyCon "V24KCoKind" "HeteroEq" []) hEqDecl
            ]
        -- castByKindCo :: forall (k1 :: Type) (k2 :: Type) (a :: k1) (b :: k2). (c :: a ~@k1 @k2 b) => k1 -> k2
        tyCastByKindCo =
            TAll ModeP uFlag kType
                $ TAll ModeP uFlag kType
                $ TAll ModeP uFlag (kVal (TVar n1))
                $ TAll ModeP uFlag (kVal (TVar n1))
                $ TCoArr (kVal (TVar n3)) (kVal (TVar n2)) (TVar n1) (TVar n0)
                $ tArrLifted ModeP uFlag TMultMany (TVar n4) (TVar n3)
        castByKindCoExpr =
            ETLam ModeP kType
                $ ETLam ModeP kType
                $ ETLam ModeP (kVal (TVar n1))
                $ ETLam ModeP (kVal (TVar n1))
                $ ECoLam (TVar n1) (TVar n0)
                $ ELam ModeP TMultMany (TVar n4)
                $ ECast (EVar n0) (CoKindDom (KCoKind (CoVar n1)))
        -- proxyKindCast :: forall (k1 :: Type) (k2 :: Type) (a :: k1) (b :: k2). (c :: a ~@k1 @k2 b) => Proxy k1 a -> Proxy k2 b
        tyProxyKindCast =
            TAll ModeP uFlag kType
                $ TAll ModeP uFlag kType
                $ TAll ModeP uFlag (kVal (TVar n1))
                $ TAll ModeP uFlag (kVal (TVar n1))
                $ TCoArr (kVal (TVar n3)) (kVal (TVar n2)) (TVar n1) (TVar n0)
                $ tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (tConApp n0 [TVar n4, TVar n2])
                    (tConApp n0 [TVar n3, TVar n1])
        proxyKindCastExpr =
            ETLam ModeP kType
                $ ETLam ModeP kType
                $ ETLam ModeP (kVal (TVar n1))
                $ ETLam ModeP (kVal (TVar n1))
                $ ECoLam (TVar n1) (TVar n0)
                $ ELam ModeP TMultMany (tConApp n0 [TVar n4, TVar n2])
                $ ECast
                    (EVar n0)
                    ( CoCon
                        n0
                        [ CoKindDom (KCoKind (CoVar n1))
                        , CoVar n1
                        ]
                    )
    v24Mod <-
        mkMod
            "V24KCoKind"
            []
            decls
            []
            [ mkBind "V24KCoKind" "castByKindCo" OhsVerified (Just tyCastByKindCo) (Just castByKindCoExpr)
            , mkBind "V24KCoKind" "proxyKindCast" OhsVerified (Just tyProxyKindCast) (Just proxyKindCastExpr)
            ]
    v24Bytes <- expectRight (encodeOhs v24Mod) "encode v24Mod"
    v24Stats <- expectRight (inspectOhsBytes v24Bytes) "inspect v24Mod bytes"
    expect (stVersion v24Stats == ohsVersion) "inspect must report current ohsVersion"
    let staleV23 = LBS.take 4 v24Bytes <> LBS.pack [0, 0, 0, 23] <> LBS.drop 8 v24Bytes
    expectLeftWith "unsupported .ohs version 23" (decodeOhs staleV23) "reject stale v23 header"
    v24Rt <- expectRight (decodeOhs v24Bytes) "decode v24Mod"
    expect (v24Rt == v24Mod) "v24Mod wire round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v24Rt) "v24Mod kernel check"
    -- Lossless .ohs -> .dhs -> parse -> elaborate -> kernel check round-trip (including kkind and ~@k1 @k2).
    v24Dhs <- expectRight (renderOhsToDhs Nothing v24Rt) "v24 renderOhsToDhs"
    expect ("kkind " `isInfixOf` v24Dhs && "~@" `isInfixOf` v24Dhs) "v24 .dhs must render kkind and explicit ~@ endpoint kinds"
    v24Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v24Dhs))) "v24 parseSurfaceFileBytes"
    v24FromDhs <- expectRight (surfaceFileToOhs "V24KCoKind" "" v24Parsed) "v24 surfaceFileToOhs"
    _ <- expectRight (checkLinkedOhs True True False [] v24FromDhs) "v24 lossless .ohs <-> .dhs kernel check"
    -- Negative control: mismatched endpoint kinds on TCoArr must fail kernel check.
    let badTy =
            TAll ModeP uFlag kType
                $ TAll ModeP uFlag kType
                $ TAll ModeP uFlag (kVal (TVar n1))
                $ TAll ModeP uFlag (kVal (TVar n1))
                $ TCoArr (kVal (TVar n2)) (kVal (TVar n3)) (TVar n1) (TVar n0)
                $ tArrLifted ModeP uFlag TMultMany (TVar n4) (TVar n3)
    badMod <- mkMod "V24BadKinds" [] decls [] [mkBind "V24BadKinds" "bad" OhsVerified (Just badTy) (Just castByKindCoExpr)]
    expectLeftWith "verification failed in V24BadKinds" (checkLinkedOhs True False False [] badMod{ohsKernelChecked = True}) "mismatched TCoArr endpoint kinds must fail"
    putStrLn "PASS TestOhsLink: KCoKind & explicit TCoArr/SEq/TDelayed round-trip, .ohs <-> .dhs, stale v23 rejection, and negative control"

-- | Test v26 wire round-trip, stale headers, explicit submultiplicity classifiers, lossless .dhs round-trip, and primop target-width checks.
testOptionA2V26 :: IO ()
testOptionA2V26 = do
    let intRep = TRepScalar SIntRep
        liftedRep = TRepBoxed (TLevVal LevLifted)
        zeroBitRep = TRepTuple []
        hInt = TTypeHead SortType intRep
        hInt8 = TTypeHead SortType (TRepScalar SInt8Rep)
        hWord64 = TTypeHead SortType (TRepScalar SWord64Rep)
        hAddr = TTypeHead SortType (TRepScalar SAddrRep)
        hState = TTypeHead SortType zeroBitRep
        tupleRs = [intRep, liftedRep]
        tupleTs = [TPrim PInt, TMatchability]
        hTuple = TTypeHead SortType (TRepTuple tupleRs)
        sumRs = [intRep, liftedRep]
        sumTs = [TPrim PInt, TMatchability]
        hSum = TTypeHead SortType (TRepSum sumRs)
        tyPrim1 = TArr ModeP uFlag TMultMany hInt hInt (TPrim PInt) (TPrim PInt)
        exprPrim1 = ELam ModeP TMultMany (TPrim PInt) (EPrimOp1 Int64Bits OpIntNeg (EVar n0))
        tyPrim2 = TArr ModeP uFlag TMultMany hInt8 (TTypeHead SortType liftedRep) (TPrim PInt8) (TArr ModeP uFlag TMultMany hInt8 hInt8 (TPrim PInt8) (TPrim PInt8))
        exprPrim2 = ELam ModeP TMultMany (TPrim PInt8) (ELam ModeP TMultMany (TPrim PInt8) (EPrimOp2 Int64Bits (OpIntSArith W8 ArithAdd) (EVar n1) (EVar n0)))
        tyFixedLits = TArr ModeP uFlag TMultMany hAddr (TTypeHead SortType liftedRep) (TPrim PAddr) (TArr ModeP uFlag TMultMany hWord64 hInt8 (TPrim PWord64) (TPrim PInt8))
        exprFixedLits = ELam ModeP TMultMany (TPrim PAddr) (ELam ModeP TMultMany (TPrim PWord64) (ELit (int8Lit (-7))))
        tyNullAddr = TArr ModeP uFlag TMultMany typeHeadLifted hAddr TMatchability (TPrim PAddr)
        exprNullAddr = ELam ModeP TMultMany TMatchability (ELit (LAddr BZero))
        tyWord64Const = TArr ModeP uFlag TMultMany typeHeadLifted hWord64 TMatchability (TPrim PWord64)
        exprWord64Const = ELam ModeP TMultMany TMatchability (ELit (word64Lit 99))
        tyTupleRound = TArr ModeP uFlag TMultMany hInt hInt (TPrim PInt) (TPrim PInt)
        exprTupleRound =
            ELam ModeP TMultMany (TPrim PInt) $
                ECaseUTuple
                    (EUTuple tupleRs tupleTs [EVar n0, EMatch Matchable])
                    (TPrim PInt)
                    (ELam ModeP TMultMany (TPrim PInt) (ELam ModeP TMultMany TMatchability (EVar n1)))
        tySumRound = TArr ModeP uFlag TMultMany hSum hInt (TUnboxedSum sumRs sumTs) (TPrim PInt)
        exprSumRound =
            ELam ModeP TMultMany (TUnboxedSum sumRs sumTs) $
                ECaseUSum
                    (EVar n0)
                    (TPrim PInt)
                    [ ELam ModeP TMultMany (TPrim PInt) (EVar n0)
                    , ELam ModeP TMultMany TMatchability (ELit (intLit 0))
                    ]
        tyMkSum = TArr ModeP uFlag TMultMany hInt hSum (TPrim PInt) (TUnboxedSum sumRs sumTs)
        exprMkSum = ELam ModeP TMultMany (TPrim PInt) (EUSum sumRs sumTs n0 (EVar n0))
        tyPassState = TAll ModeP uFlag kType (TArr ModeP uFlag TMultMany hState hState (TStatePrim (TVar n0)) (TStatePrim (TVar n0)))
        exprPassState = ETLam ModeP kType (ELam ModeP TMultMany (TStatePrim (TVar n0)) (ECast (EVar n0) (CoStatePrim (CoRefl (TVar n1)))))
        tyRepPolyEndo =
            TAll ModeP uFlag (kVal TRuntimeRep)
                $ TAll ModeP uFlag (kTypeRep (TVar n0))
                $ tArrLifted
                    ModeP
                    uFlag
                    TMultMany
                    (TArr ModeP uFlag TMultMany (TTypeHead SortType (TVar n1)) (TTypeHead SortType (TVar n1)) (TVar n0) (TVar n0))
                    (TArr ModeP uFlag TMultMany (TTypeHead SortType (TVar n1)) (TTypeHead SortType (TVar n1)) (TVar n0) (TVar n0))
        exprRepPolyEndo =
            ETLam ModeP (kVal TRuntimeRep)
                $ ETLam ModeP (kTypeRep (TVar n0))
                $ ELam ModeP TMultMany (TArr ModeP uFlag TMultMany (TTypeHead SortType (TVar n1)) (TTypeHead SortType (TVar n1)) (TVar n0) (TVar n0)) (EVar n0)
        tyTupleCong =
            TArr ModeP uFlag TMultMany hTuple hTuple (TUnboxedTuple tupleRs tupleTs) (TUnboxedTuple tupleRs tupleTs)
        exprTupleCong =
            ELam ModeP TMultMany (TUnboxedTuple tupleRs tupleTs) $
                ECastR (EVar n0) (RCoUTuple tupleRs [RCoRefl (TPrim PInt), RCoRefl TMatchability])
        tySumCong =
            TArr ModeP uFlag TMultMany hSum hSum (TUnboxedSum sumRs sumTs) (TUnboxedSum sumRs sumTs)
        exprSumCong =
            ELam ModeP TMultMany (TUnboxedSum sumRs sumTs) $
                ECastR (EVar n0) (RCoUSum sumRs [RCoRefl (TPrim PInt), RCoRefl TMatchability])
        -- Both heads differ. Reversing them cannot preserve the endpoint types.
        inner w = TArr ModeP uFlag w hInt hInt8 (TPrim PInt) (TPrim PInt8)
        relax ha hb = SMCoOne ModeP uFlag TMultMany ha hb (TPrim PInt) (TPrim PInt8)
        outer w = TArr ModeP uFlag TMultMany hWord64 typeHeadLifted (TPrim PWord64) (inner w)
        lifted ha hb = SMCoArr ModeP uFlag TMultMany ha hb (SMCoRefl (TPrim PWord64)) (relax hInt hInt8)
        tyOf arr = tArrLifted ModeP uFlag TMultMany (arr TMultOne) (arr TMultMany)
        weaken arr sc = ELam ModeP TMultMany (arr TMultOne) (ESubMult (EVar n0) sc)
        oneBody = weaken inner (relax hInt hInt8)
        arrBody = weaken outer (lifted hWord64 typeHeadLifted)
    v26Mod0 <-
        mkMod
            "V26OptionA2"
            []
            []
            []
            [ mkBind "V26OptionA2" "negInt" OhsVerified (Just tyPrim1) (Just exprPrim1)
            , mkBind "V26OptionA2" "addInt8" OhsVerified (Just tyPrim2) (Just exprPrim2)
            , mkBind "V26OptionA2" "fixedLits" OhsVerified (Just tyFixedLits) (Just exprFixedLits)
            , mkBind "V26OptionA2" "nullAddrVal" OhsVerified (Just tyNullAddr) (Just exprNullAddr)
            , mkBind "V26OptionA2" "word64Val" OhsVerified (Just tyWord64Const) (Just exprWord64Const)
            , mkBind "V26OptionA2" "tupleRound" OhsVerified (Just tyTupleRound) (Just exprTupleRound)
            , mkBind "V26OptionA2" "sumRound" OhsVerified (Just tySumRound) (Just exprSumRound)
            , mkBind "V26OptionA2" "mkSum0" OhsVerified (Just tyMkSum) (Just exprMkSum)
            , mkBind "V26OptionA2" "passState" OhsVerified (Just tyPassState) (Just exprPassState)
            , mkBind "V26OptionA2" "repPolyEndo" OhsVerified (Just tyRepPolyEndo) (Just exprRepPolyEndo)
            , mkBind "V26OptionA2" "tupleCong" OhsVerified (Just tyTupleCong) (Just exprTupleCong)
            , mkBind "V26OptionA2" "sumCong" OhsVerified (Just tySumCong) (Just exprSumCong)
            , mkBind "V26OptionA2" "relaxOne" OhsVerified (Just (tyOf inner)) (Just oneBody)
            , mkBind "V26OptionA2" "relaxArr" OhsVerified (Just (tyOf outer)) (Just arrBody)
            ]
    let v26Mod = v26Mod0{ohsTargetWidth = Just Int64Bits}
    v26Bytes <- expectRight (encodeOhs v26Mod) "encode v26Mod"
    v26Stats <- expectRight (inspectOhsBytes v26Bytes) "inspect v26Mod bytes"
    expect (stVersion v26Stats == ohsVersion && stVersion v26Stats == 26) "inspect must report v26"
    let staleV25 = LBS.take 4 v26Bytes <> LBS.pack [0, 0, 0, 25] <> LBS.drop 8 v26Bytes
    expectLeftWith "unsupported .ohs version 25" (decodeOhs staleV25) "reject stale v25 header"
    expectLeftWith "unsupported .ohs version 25" (inspectOhsBytes staleV25) "do not inspect stale v25 nodes as v26"
    let staleV24 = LBS.take 4 v26Bytes <> LBS.pack [0, 0, 0, 24] <> LBS.drop 8 v26Bytes
    expectLeftWith "unsupported .ohs version 24" (decodeOhs staleV24) "reject stale v24 header"
    let wrongWidth32 = LBS.take 8 v26Bytes <> LBS.singleton 32 <> LBS.drop 9 v26Bytes
    expectLeftWith "PrimOp1 width disagrees" (decodeOhs wrongWidth32) "reject mismatched target width on PrimOp1"
    v26Rt <- expectRight (decodeOhs v26Bytes) "decode v26Mod"
    expect (v26Rt == v26Mod) "v26Mod wire round-trip mismatch"
    _ <- expectRight (checkLinkedOhs True True False [] v26Rt) "v26Mod kernel check"
    v26Dhs <- expectRight (renderOhsToDhs Nothing v26Rt) "v26 renderOhsToDhs"
    expect ("smOneHead " `isInfixOf` v26Dhs && "smArrHead " `isInfixOf` v26Dhs) "v26 must print both classifiers"
    v26Parsed <- expectRight (parseSurfaceFileBytes (BS.pack (map (fromIntegral . fromEnum) v26Dhs))) "v26 parseSurfaceFileBytes"
    v26FromDhs <- expectRight (surfaceFileToOhs "V26OptionA2" "" v26Parsed) "v26 surfaceFileToOhs"
    _ <- expectRight (checkLinkedOhs True True False [] v26FromDhs) "v26 lossless .ohs <-> .dhs kernel check"
    let bodies = map ohbBody (ohsBindings v26FromDhs)
    expect (Just oneBody `elem` bodies && Just arrBody `elem` bodies) "submultiplicity bodies must survive .dhs round-trip"
    let swapped label arr sc = do
            bad <- mkMod label [] [] [] [mkBind label "swapped" OhsVerified (Just (tyOf arr)) (Just (weaken arr sc))]
            expectLeftWith ("verification failed in " ++ label) (checkLinkedOhs True False False [] bad{ohsKernelChecked = True}) "reject swapped classifier heads"
    swapped "BadOneHead" inner (relax hInt8 hInt)
    swapped "BadArrHead" outer (lifted typeHeadLifted hWord64)
    putStrLn "PASS TestOhsLink: v26 (Kind/TTypeHead, 172 primops, unboxed tuples/sums, State#, stale v24/v25 rejection, submultiplicity heads, .ohs <-> .dhs)"

main :: IO ()
main = do
    args <- getArgs
    testNonPrefixRemap
    testStructuralTwins
    testPromotedFamilyRemap
    testTransparentCrossModule
    testDiamondAndBundledDecls
    testAbiStability
    testSyntheticTamper
    testOldFormat
    testIntAddTarget
    testIntAddSurface
    testTransparentGroupAbi
    testSearchPathDiscovery
    testBundleAndTreeShake
    testRegisteredNeutralV19
    testIdxFamilyV20
    testParamPatAndRepeatV21
    testRegisteredNeutralExtendedV21
    testPromotedGadtV22
    testSizedPhase2V23
    testKCoKindV24
    testOptionA2V26
    case args of
        [] -> pure ()
        [upPath, downPath] -> testExportedPair upPath downPath
        _ -> putStrLn "usage: test-ohs-link [UPSTREAM.ohs DOWNSTREAM.ohs]" >> exitFailure
    when (null args) $ putStrLn "PASS TestOhsLink: all synthetic linking tests passed"

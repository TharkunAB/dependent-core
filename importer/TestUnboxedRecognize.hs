{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Verification runner for "DHCore.Dep.Prim.RuntimeRep" and
"DHCore.DepImport.RuntimeRep".

Verifies:
  1. Pure 'RuntimeRepVal' / 'RuntimeRepTerm' algebra, STG strictness,
     zero-bit slot flattening, and 'ExtUnliftedRep' compatibility.
  2. Real GHC API compilation of @importer/examples/DepUnboxed.hs@ at @-O0@
     and @-O2@: unboxed tuples (arities 0..3), unboxed sums (arities 2..3),
     nested aggregates, constructors, case scrutinees/alternatives,
     @ConcreteRep@/@LiftedRep@ checks, and @VecRep@ rejection.
  3. Real GHC API compilation of @importer/examples/DepLevity.hs@ at @-O0@
     and @-O2@: @forall r :: RuntimeRep. TYPE r@, @forall l :: Levity.
     TYPE (BoxedRep l)@, @CONSTRAINT r@, @Constraint@, @State# s :: TYPE
     ZeroBitRep@, and type-family @RuntimeRep@ fail-closed rejection.
-}
module TestUnboxedRecognize (main) where

import Control.Monad (forM_, unless)
import DHCore.Dep.Prim.Ops (ExtPrimTy (..), ExtUnliftedRep (..))
import DHCore.Dep.Prim.RuntimeRep (
    LevityTerm (..),
    RuntimeRepTerm (..),
    RuntimeRepVal (..),
    ScalarRep (..),
    SortTyCon (..),
    binderAdmissibleForDepFun,
    binderAdmissibleForLazyLet,
    concreteRep,
    embedRep,
    eqRuntimeRepVal,
    extPrimToRep,
    extUnliftedToRep,
    fieldIsStrict,
    isConcreteRep,
    isEmptyRepList,
    isLiftedRep,
    isLiftedSoloRep,
    isZeroBitRep,
    repSlots,
    repToExtUnlifted,
    rrAddrRep,
    rrDoubleRep,
    rrFloatRep,
    rrInt8Rep,
    rrIntRep,
    rrLiftedRep,
    rrLiftedSoloRep,
    rrUnliftedRep,
    rrWord8Rep,
    rrWordRep,
    rrZeroBitRep,
 )
import DHCore.DepImport.RuntimeRep (
    RecognizedKind (..),
    UnboxedConInfo (..),
    UnboxedTyInfo (..),
    checkConcreteRep,
    checkConcreteTypeRep,
    checkLiftedBinderRep,
    recognizeKindRep,
    recognizeUnboxedDataCon,
    recognizeUnboxedTy,
 )
import Data.Either (isLeft)
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, isNothing)
import GHC (
    CoreModule (..),
    compileToCoreModule,
    compileToCoreSimplified,
    getSessionDynFlags,
    runGhc,
    setSessionDynFlags,
 )
import GHC.Core qualified as Core
import GHC.Core.DataCon (DataCon)
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.Type (coreView, splitForAllTyCoVars, splitFunTys)
import GHC.Core.Utils (exprType)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink), updOptLevel)
import GHC.Types.Id (Id, idType, isDataConId_maybe)
import GHC.Types.Name (getOccString)
import GHC.Types.Var (TyVar, isId, tyVarKind)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)
import System.Environment (getArgs)

pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

assertBool :: String -> Bool -> IO ()
assertBool msg ok = unless ok (fail ("FAIL: " ++ msg))

-- | Verify pure RuntimeRep algebra, strictness, zero-bit slots, and ExtUnliftedRep roundtrips.
checkPureAlgebra :: IO ()
checkPureAlgebra = do
    let allExtUnlifted =
            [ EIntRep
            , EWordRep
            , EFloatRep
            , EDoubleRep
            , EBoxedUnliftedRep
            , EZeroBitRep
            , ELiftedSoloRep
            , EAddrRep
            , EInt8Rep
            , EInt16Rep
            , EInt32Rep
            , EInt64Rep
            , EWord8Rep
            , EWord16Rep
            , EWord32Rep
            , EWord64Rep
            ]
    forM_ allExtUnlifted $ \u -> do
        let rv = extUnliftedToRep u
        assertBool ("extUnlifted roundtrip failed for " ++ show u) (repToExtUnlifted rv == Just u)
        assertBool ("unlifted rep must be strict: " ++ show u) (fieldIsStrict rv)
        assertBool ("unlifted rep must not be lifted: " ++ show u) (not (isLiftedRep rv))
        assertBool ("unlifted rep must fail DepFun admissibility: " ++ show u) (not (binderAdmissibleForDepFun rv))
        assertBool ("unlifted rep must fail lazy let admissibility: " ++ show u) (not (binderAdmissibleForLazyLet rv))
        assertBool ("embedded rep must be concrete: " ++ show u) (isConcreteRep (embedRep rv :: RuntimeRepTerm Int))
        assertBool ("concreteRep . embedRep failed: " ++ show u) (concreteRep (embedRep rv :: RuntimeRepTerm Int) == Just rv)
    assertBool "LiftedRep is lifted" (isLiftedRep rrLiftedRep)
    assertBool "LiftedRep is lazy" (not (fieldIsStrict rrLiftedRep))
    assertBool "LiftedRep admissible for DepFun" (binderAdmissibleForDepFun rrLiftedRep)
    assertBool "LiftedRep admissible for lazy let" (binderAdmissibleForLazyLet rrLiftedRep)
    assertBool "LiftedRep not in ExtUnliftedRep" (isNothing (repToExtUnlifted rrLiftedRep))
    assertBool "Solo# is lifted solo rep" (isLiftedSoloRep rrLiftedSoloRep)
    assertBool "Solo# itself is strict" (fieldIsStrict rrLiftedSoloRep)
    assertBool "ZeroBitRep is zero-bit" (isZeroBitRep rrZeroBitRep && isEmptyRepList (repSlots rrZeroBitRep))
    let nestedZero = RRTuple [rrZeroBitRep, RRTuple [rrZeroBitRep]]
        mixedTuple = RRTuple [rrIntRep, rrZeroBitRep, RRTuple [rrLiftedRep, rrWord8Rep]]
        zeroSum = RRSum [rrZeroBitRep, rrZeroBitRep]
        openRep = RTVar (0 :: Int)
        openBoxed = RTBoxed (LTVar (0 :: Int))
    assertBool "nested ZeroBitRep tuple is zero-bit" (isZeroBitRep nestedZero && null (repSlots nestedZero))
    assertBool "mixed tuple slots drop zero-bit leaves" (repSlots mixedTuple == [rrIntRep, rrLiftedRep, rrWord8Rep])
    assertBool "unboxed sum of zero-bit arms carries a tag and is not zero-bit" (not (isZeroBitRep zeroSum))
    assertBool "open RTVar is not concrete" (not (isConcreteRep openRep) && isNothing (concreteRep openRep))
    assertBool "open BoxedRep l is not concrete" (not (isConcreteRep openBoxed) && isNothing (concreteRep openBoxed))
    assertBool "eqRuntimeRepVal matches equal tuples" (isJust (eqRuntimeRepVal mixedTuple mixedTuple))
    assertBool "eqRuntimeRepVal distinguishes scalar vs boxed" (isNothing (eqRuntimeRepVal rrIntRep rrUnliftedRep))
    assertBool "extPrimToRep EPAddr == rrAddrRep" (extPrimToRep EPAddr == rrAddrRep)
    assertBool "extPrimToRep EPInt8 == rrInt8Rep" (extPrimToRep EPInt8 == rrInt8Rep)
    assertBool "extPrimToRep EPFloat == rrFloatRep" (extPrimToRep EPFloat == rrFloatRep)
    assertBool "extPrimToRep EPDouble == rrDoubleRep" (extPrimToRep EPDouble == rrDoubleRep)
    putStrLn "PASS pure RuntimeRep algebra, strictness, zero-bit slots, and roundtrips"

-- | Compile a fixture file to Core via GHC API.
compileFixture :: FilePath -> FilePath -> Int -> Bool -> FilePath -> IO (Map.Map String (Id, Core.CoreExpr))
compileFixture libdir outDir optLevel simplify file = runGhc (Just libdir) $ do
    flags0 <- getSessionDynFlags
    let flags1 =
            (updOptLevel optLevel flags0)
                { ghcLink = NoLink
                , objectDir = Just outDir
                , hiDir = Just outDir
                }
    _ <- setSessionDynFlags flags1
    cm <- if simplify then compileToCoreSimplified file else compileToCoreModule file
    let pairs = Core.flattenBinds (cm_binds cm)
    pure (Map.fromList [(getOccString v, (v, rhs)) | (v, rhs) <- pairs])

-- | Split leading forall binders, arrow argument types, and result type.
splitSig :: R.Type -> ([TyVar], [R.Type], R.Type)
splitSig ty0 =
    let (bs, body) = splitForAllTyCoVars (unwrap ty0)
        (_, args, res) = splitFunTys (unwrap body)
     in (map snd bs, map R.scaledThing args, res)
  where
    unwrap t = maybe t unwrap (coreView t)

-- | Collect all unboxed DataCon uses (applications and case alternatives), value binders, and case scrutinees.
collectUnboxedCore :: Core.CoreExpr -> ([DataCon], [R.Type], [R.Type])
collectUnboxedCore = go
  where
    go expr = case expr of
        Core.Var v
            | Just dc <- isDataConId_maybe v
            , isJust (recognizeUnboxedDataCon dc) ->
                ([dc], [], [])
        Core.Tick _ e -> go e
        Core.Cast e _ -> go e
        Core.Lam b body ->
            let (dcs, bs, scs) = go body
             in if isId b then (dcs, idType b : bs, scs) else (dcs, bs, scs)
        Core.App f a -> combine [go f, go a]
        Core.Let (Core.NonRec b rhs) body ->
            combine [([], [idType b | isId b], []), go rhs, go body]
        Core.Let (Core.Rec ps) body ->
            combine ([([], [idType b | (b, _) <- ps, isId b], [])] ++ map (go . snd) ps ++ [go body])
        Core.Case scrut b _ alts ->
            let altDcs = [dc | Core.Alt (Core.DataAlt dc) _ _ <- alts, isJust (recognizeUnboxedDataCon dc)]
                altBndrs = [idType v | Core.Alt _ vs _ <- alts, v <- vs, isId v]
             in combine ([go scrut, (altDcs, idType b : altBndrs, [exprType scrut])] ++ [go rhs | Core.Alt _ _ rhs <- alts])
        _ -> ([], [], [])
    combine xs =
        ( concat [a | (a, _, _) <- xs]
        , concat [b | (_, b, _) <- xs]
        , concat [c | (_, _, c) <- xs]
        )

-- | Verify all positive and negative bindings in @DepUnboxed.hs@ at a given optimization level.
checkUnboxedFixture :: String -> FilePath -> FilePath -> Int -> Bool -> FilePath -> IO ()
checkUnboxedFixture label libdir outDir optLevel simplify file = do
    binds <- compileFixture libdir outDir optLevel simplify file
    let expectedSigSpecs =
            [ ("mkUnit0", Just (UTTuple 0 [] []), [rrZeroBitRep], rrZeroBitRep, [True])
            , ("mkSoloLifted", Just (UTTuple 1 [embedRep rrLiftedRep] []), [rrLiftedRep], rrLiftedSoloRep, [False])
            , ("unSoloLifted", Nothing, [rrLiftedSoloRep], rrLiftedRep, [True])
            , ("mkSoloInt", Just (UTTuple 1 [embedRep rrIntRep] []), [rrIntRep], RRTuple [rrIntRep], [True])
            , ("unSoloInt", Nothing, [RRTuple [rrIntRep]], rrIntRep, [True])
            , ("mkPairMixed", Just (UTTuple 2 [embedRep rrIntRep, embedRep rrLiftedRep] []), [rrIntRep, rrLiftedRep], RRTuple [rrIntRep, rrLiftedRep], [True, False])
            , ("matchPairMixed", Nothing, [RRTuple [rrIntRep, rrLiftedRep]], rrIntRep, [True])
            , ("mkPairUnlifted", Just (UTTuple 2 [embedRep rrWord8Rep, embedRep rrDoubleRep] []), [rrWord8Rep, rrDoubleRep], RRTuple [rrWord8Rep, rrDoubleRep], [True, True])
            , ("mkTripleMixed", Just (UTTuple 3 [embedRep rrIntRep, embedRep rrLiftedRep, embedRep rrWordRep] []), [rrIntRep, rrLiftedRep, rrWordRep], RRTuple [rrIntRep, rrLiftedRep, rrWordRep], [True, False, True])
            , ("matchTripleMixed", Nothing, [RRTuple [rrIntRep, rrLiftedRep, rrWordRep]], rrIntRep, [True])
            , ("mkSum2L", Just (UTSum 2 [embedRep rrIntRep, embedRep rrLiftedRep] []), [rrIntRep], RRSum [rrIntRep, rrLiftedRep], [True])
            , ("mkSum2R", Just (UTSum 2 [embedRep rrIntRep, embedRep rrLiftedRep] []), [rrLiftedRep], RRSum [rrIntRep, rrLiftedRep], [False])
            , ("matchSum2", Nothing, [RRSum [rrIntRep, rrLiftedRep]], rrIntRep, [True])
            , ("mkSum3A", Just (UTSum 3 [embedRep rrIntRep, embedRep rrWordRep, embedRep rrLiftedRep] []), [rrIntRep], RRSum [rrIntRep, rrWordRep, rrLiftedRep], [True])
            , ("mkSum3B", Just (UTSum 3 [embedRep rrIntRep, embedRep rrWordRep, embedRep rrLiftedRep] []), [rrWordRep], RRSum [rrIntRep, rrWordRep, rrLiftedRep], [True])
            , ("mkSum3C", Just (UTSum 3 [embedRep rrIntRep, embedRep rrWordRep, embedRep rrLiftedRep] []), [rrLiftedRep], RRSum [rrIntRep, rrWordRep, rrLiftedRep], [False])
            , ("matchSum3", Nothing, [RRSum [rrIntRep, rrWordRep, rrLiftedRep]], rrIntRep, [True])
            , ("mkNestedTupleInSum", Just (UTSum 2 [embedRep (RRTuple [rrIntRep, rrLiftedRep]), embedRep rrWordRep] []), [rrIntRep, rrLiftedRep], RRSum [RRTuple [rrIntRep, rrLiftedRep], rrWordRep], [True, False])
            , ("matchNestedTupleInSum", Nothing, [RRSum [RRTuple [rrIntRep, rrLiftedRep], rrWordRep]], rrIntRep, [True])
            , ("mkNestedSumInTuple", Just (UTTuple 2 [embedRep (RRSum [rrIntRep, rrWordRep]), embedRep rrLiftedRep] []), [rrWordRep, rrLiftedRep], RRTuple [RRSum [rrIntRep, rrWordRep], rrLiftedRep], [True, False])
            , ("matchNestedSumInTuple", Nothing, [RRTuple [RRSum [rrIntRep, rrWordRep], rrLiftedRep]], rrIntRep, [True])
            ]
    totalDcs <-
        fmap sum $
            mapM
                ( \(nm, mExpResInfo, expArgReps, expResRep, expStricts) -> do
                    (v, rhs) <- maybe (fail ("FAIL (" ++ label ++ "): missing binding " ++ nm)) pure (Map.lookup nm binds)
                    let (_, argTys, resTy) = splitSig (idType v)
                    gotArgReps <- mapM (either (\e -> fail ("FAIL (" ++ label ++ ") " ++ nm ++ " arg rep: " ++ e)) pure . checkConcreteTypeRep) argTys
                    gotResRep <- either (\e -> fail ("FAIL (" ++ label ++ ") " ++ nm ++ " res rep: " ++ e)) pure (checkConcreteTypeRep resTy)
                    assertBool (label ++ " " ++ nm ++ ": arg reps mismatch: " ++ show gotArgReps ++ " vs " ++ show expArgReps) (gotArgReps == expArgReps)
                    assertBool (label ++ " " ++ nm ++ ": res rep mismatch: " ++ show gotResRep ++ " vs " ++ show expResRep) (gotResRep == expResRep)
                    assertBool (label ++ " " ++ nm ++ ": strictness flags mismatch") (map fieldIsStrict gotArgReps == expStricts)
                    forM_ (zip argTys gotArgReps) $ \(at, ar) ->
                        if isLiftedRep ar
                            then assertBool (label ++ " " ++ nm ++ ": lifted arg must pass checkLiftedBinderRep") (checkLiftedBinderRep at == Right ())
                            else assertBool (label ++ " " ++ nm ++ ": unlifted arg must fail checkLiftedBinderRep") (isLeft (checkLiftedBinderRep at))
                    resInfo <- either (\e -> fail ("FAIL (" ++ label ++ ") " ++ nm ++ " recognizeUnboxedTy: " ++ e)) pure (recognizeUnboxedTy resTy)
                    case (mExpResInfo, resInfo) of
                        (Just (UTTuple n rs _), Just (UTTuple n' rs' _)) ->
                            assertBool (label ++ " " ++ nm ++ ": tuple info mismatch") (n == n' && rs == rs')
                        (Just (UTSum n rs _), Just (UTSum n' rs' _)) ->
                            assertBool (label ++ " " ++ nm ++ ": sum info mismatch") (n == n' && rs == rs')
                        (Nothing, Nothing) -> pure ()
                        _ -> fail ("FAIL (" ++ label ++ ") " ++ nm ++ ": unexpected UnboxedTyInfo on result")
                    let (dcs, bndTys, scrutTys) = collectUnboxedCore rhs
                    forM_ (bndTys ++ scrutTys) $ \bt ->
                        either (\e -> fail ("FAIL (" ++ label ++ ") " ++ nm ++ " ConcreteRep failed on " ++ pp bt ++ ": " ++ e)) (const (pure ())) (checkConcreteTypeRep bt)
                    forM_ dcs $ \dc ->
                        assertBool (label ++ " " ++ nm ++ ": unrecognized unboxed DataCon " ++ pp dc) (isJust (recognizeUnboxedDataCon dc))
                    pure (length dcs)
                )
                expectedSigSpecs
    assertBool (label ++ ": expected >= 25 unboxed DataCon occurrences, got " ++ show totalDcs) (totalDcs >= 25)
    -- Verify specific unboxed tuple arities (0..3) and sum tags (arity 2: 0..1, arity 3: 0..2).
    forM_
        [ ("mkUnit0", UCTupleCon 0)
        , ("mkSoloLifted", UCTupleCon 1)
        , ("mkSoloInt", UCTupleCon 1)
        , ("mkPairMixed", UCTupleCon 2)
        , ("mkTripleMixed", UCTupleCon 3)
        , ("mkSum2L", UCSumCon 2 0)
        , ("mkSum2R", UCSumCon 2 1)
        , ("mkSum3A", UCSumCon 3 0)
        , ("mkSum3B", UCSumCon 3 1)
        , ("mkSum3C", UCSumCon 3 2)
        ]
        $ \(nm, expectedCon) -> do
            (_, rhs) <- maybe (fail ("FAIL (" ++ label ++ "): missing " ++ nm)) pure (Map.lookup nm binds)
            let (dcs, _, _) = collectUnboxedCore rhs
            assertBool
                (label ++ " " ++ nm ++ ": expected " ++ show expectedCon ++ ", got " ++ show (map recognizeUnboxedDataCon dcs))
                (Just expectedCon `elem` map recognizeUnboxedDataCon dcs)
    -- Negative control: negVecId :: Int64X2# -> Int64X2# must reject VecRep fail-closed.
    (vecId, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing negVecId")) pure (Map.lookup "negVecId" binds)
    let (_, vecArgs, vecRes) = splitSig (idType vecId)
    forM_ (vecArgs ++ [vecRes]) $ \vt -> case checkConcreteTypeRep vt of
        Left err ->
            assertBool
                (label ++ " negVecId: unexpected error: " ++ err)
                ("unsupported SIMD vector RuntimeRep (VecRep):" `isPrefixOf` err)
        Right rv -> fail ("FAIL (" ++ label ++ "): negVecId unexpectedly accepted with " ++ show rv)
    putStrLn
        ( "PASS DepUnboxed ("
            ++ label
            ++ "): "
            ++ show (length expectedSigSpecs)
            ++ " positive bindings, "
            ++ show totalDcs
            ++ " unboxed DataCons, VecRep rejected fail-closed"
        )

-- | Verify representation/levity polymorphism, CONSTRAINT r, State# s, and family-rep rejection in @DepLevity.hs@.
checkLevityFixture :: String -> FilePath -> FilePath -> Int -> Bool -> FilePath -> IO ()
checkLevityFixture label libdir outDir optLevel simplify file = do
    binds <- compileFixture libdir outDir optLevel simplify file

    -- 1. repPolyEndo :: forall (r :: RuntimeRep) (a :: TYPE r). (a -> a) -> a -> a
    (vEndo, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing repPolyEndo")) pure (Map.lookup "repPolyEndo" binds)
    let (endoTvs, endoArgs, endoRes) = splitSig (idType vEndo)
    case endoTvs of
        [rTv, aTv] -> do
            assertBool (label ++ " repPolyEndo: r :: RuntimeRep") (recognizeKindRep (tyVarKind rTv) == Right RKRuntimeRep)
            assertBool (label ++ " repPolyEndo: a :: TYPE r") (recognizeKindRep (tyVarKind aTv) == Right (RKRep SortType (RTVar rTv)))
            assertBool (label ++ " repPolyEndo: a is non-concrete") (isLeft (checkConcreteRep (R.TyVarTy aTv)))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected tyvars on repPolyEndo: " ++ show (length endoTvs))
    case endoArgs of
        [fnTy, aTy] -> do
            assertBool (label ++ " repPolyEndo: (a -> a) is LiftedRep") (checkLiftedBinderRep fnTy == Right ())
            assertBool (label ++ " repPolyEndo: curried arg a is non-concrete") (isLeft (checkConcreteRep aTy))
            assertBool (label ++ " repPolyEndo: curried res a is non-concrete") (isLeft (checkConcreteRep endoRes))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected args on repPolyEndo: " ++ show (length endoArgs))

    -- 2. repPolyConstFun :: forall r1 r2 (a :: TYPE r1) (b :: TYPE r2). (a -> b) -> Int# -> a -> b
    (vConst, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing repPolyConstFun")) pure (Map.lookup "repPolyConstFun" binds)
    let (constTvs, constArgs, constRes) = splitSig (idType vConst)
    case constTvs of
        [r1, r2, a, b] -> do
            assertBool (label ++ " repPolyConstFun r1") (recognizeKindRep (tyVarKind r1) == Right RKRuntimeRep)
            assertBool (label ++ " repPolyConstFun r2") (recognizeKindRep (tyVarKind r2) == Right RKRuntimeRep)
            assertBool (label ++ " repPolyConstFun a") (recognizeKindRep (tyVarKind a) == Right (RKRep SortType (RTVar r1)))
            assertBool (label ++ " repPolyConstFun b") (recognizeKindRep (tyVarKind b) == Right (RKRep SortType (RTVar r2)))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected tyvars on repPolyConstFun")
    case constArgs of
        [fnTy, intTy, aTy] -> do
            assertBool (label ++ " repPolyConstFun fn lifted") (checkLiftedBinderRep fnTy == Right ())
            assertBool (label ++ " repPolyConstFun Int# concrete") (checkConcreteTypeRep intTy == Right rrIntRep)
            assertBool (label ++ " repPolyConstFun Int# not lifted") (isLeft (checkLiftedBinderRep intTy))
            assertBool (label ++ " repPolyConstFun curried a non-concrete") (isLeft (checkConcreteRep aTy))
            assertBool (label ++ " repPolyConstFun curried b non-concrete") (isLeft (checkConcreteRep constRes))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected args on repPolyConstFun")

    -- 3. levPolyId :: forall (l :: Levity) (a :: TYPE (BoxedRep l)). (a -> a) -> a -> a
    (vLev, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing levPolyId")) pure (Map.lookup "levPolyId" binds)
    case splitSig (idType vLev) of
        ([lTv, aTv], [fnArg, aArg], aRes) -> do
            assertBool (label ++ " levPolyId l :: Levity") (recognizeKindRep (tyVarKind lTv) == Right RKLevity)
            assertBool (label ++ " levPolyId a :: TYPE (BoxedRep l)") (recognizeKindRep (tyVarKind aTv) == Right (RKRep SortType (RTBoxed (LTVar lTv))))
            assertBool (label ++ " levPolyId a non-concrete") (isLeft (checkConcreteRep (R.TyVarTy aTv)))
            assertBool (label ++ " levPolyId fn arg lifted") (checkLiftedBinderRep fnArg == Right ())
            assertBool (label ++ " levPolyId curried arg/res non-concrete") (isLeft (checkConcreteRep aArg) && isLeft (checkConcreteRep aRes))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on levPolyId")

    -- 4. levPolyConst :: forall l1 l2 (a :: TYPE (BoxedRep l1)) (b :: TYPE (BoxedRep l2)). (a -> b) -> Int# -> (a -> b)
    (vLevC, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing levPolyConst")) pure (Map.lookup "levPolyConst" binds)
    case splitSig (idType vLevC) of
        ([l1, l2, a, b], _, _) -> do
            assertBool (label ++ " levPolyConst l1") (recognizeKindRep (tyVarKind l1) == Right RKLevity)
            assertBool (label ++ " levPolyConst l2") (recognizeKindRep (tyVarKind l2) == Right RKLevity)
            assertBool (label ++ " levPolyConst a") (recognizeKindRep (tyVarKind a) == Right (RKRep SortType (RTBoxed (LTVar l1))))
            assertBool (label ++ " levPolyConst b") (recognizeKindRep (tyVarKind b) == Right (RKRep SortType (RTBoxed (LTVar l2))))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on levPolyConst")

    -- 5. constraintRepPoly :: forall (r :: RuntimeRep) (c :: CONSTRAINT r) (b :: Type). CProxy c -> b -> b
    (vCRep, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing constraintRepPoly")) pure (Map.lookup "constraintRepPoly" binds)
    case splitSig (idType vCRep) of
        ([rTv, cTv, bTv], _, _) -> do
            assertBool (label ++ " constraintRepPoly r") (recognizeKindRep (tyVarKind rTv) == Right RKRuntimeRep)
            assertBool (label ++ " constraintRepPoly c :: CONSTRAINT r") (recognizeKindRep (tyVarKind cTv) == Right (RKRep SortConstraint (RTVar rTv)))
            assertBool (label ++ " constraintRepPoly b :: Type") (recognizeKindRep (tyVarKind bTv) == Right (RKRep SortType (embedRep rrLiftedRep)))
            assertBool (label ++ " constraintRepPoly c non-concrete") (isLeft (checkConcreteRep (R.TyVarTy cTv)))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on constraintRepPoly")

    -- 6. constraintLifted :: forall (c :: Constraint) (b :: Type). (c => b) -> (c => b)
    (vCLift, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing constraintLifted")) pure (Map.lookup "constraintLifted" binds)
    case splitSig (idType vCLift) of
        ([cTv, _], _, _) -> do
            assertBool (label ++ " constraintLifted c :: CONSTRAINT LiftedRep") (recognizeKindRep (tyVarKind cTv) == Right (RKRep SortConstraint (embedRep rrLiftedRep)))
            assertBool (label ++ " constraintLifted c concrete SortConstraint") (checkConcreteRep (R.TyVarTy cTv) == Right (SortConstraint, rrLiftedRep))
            case checkConcreteTypeRep (R.TyVarTy cTv) of
                Left err -> assertBool (label ++ " constraintLifted rejects SortConstraint as TYPE") ("CONSTRAINT kind where concrete TYPE rep is required:" `isPrefixOf` err)
                Right rv -> fail ("FAIL (" ++ label ++ "): constraintLifted accepted as TYPE rep: " ++ show rv)
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on constraintLifted")

    -- 7. passState and statePair (State# s :: TYPE ZeroBitRep)
    (vState, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing passState")) pure (Map.lookup "passState" binds)
    case splitSig (idType vState) of
        ([_], [sArg], sRes) -> do
            assertBool (label ++ " passState arg is State# s") (case recognizeUnboxedTy sArg of Right (Just (UTState _)) -> True; _ -> False)
            assertBool (label ++ " passState res is ZeroBitRep") (checkConcreteTypeRep sRes == Right rrZeroBitRep)
            assertBool (label ++ " passState State# is zero-bit and not lifted") (isZeroBitRep rrZeroBitRep && isLeft (checkLiftedBinderRep sArg))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on passState")

    (vStatePair, rhsStatePair) <- maybe (fail ("FAIL (" ++ label ++ "): missing statePair")) pure (Map.lookup "statePair" binds)
    case splitSig (idType vStatePair) of
        ([_], [_, _], pairRes) -> do
            pairRep <- either (\e -> fail ("FAIL (" ++ label ++ ") statePair res rep: " ++ e)) pure (checkConcreteTypeRep pairRes)
            assertBool (label ++ " statePair res rep == TupleRep [ZeroBitRep, IntRep]") (pairRep == RRTuple [rrZeroBitRep, rrIntRep])
            assertBool (label ++ " statePair STG slots == [IntRep]") (repSlots pairRep == [rrIntRep])
            pairInfo <- either (\e -> fail ("FAIL (" ++ label ++ ") statePair unboxed info: " ++ e)) pure (recognizeUnboxedTy pairRes)
            case pairInfo of
                Just (UTTuple 2 [RTTuple [], RTScalar SIntRep] _) -> pure ()
                _ -> fail ("FAIL (" ++ label ++ "): unexpected UnboxedTyInfo on statePair")
            let (spDcs, spBnds, spScruts) = collectUnboxedCore rhsStatePair
            assertBool (label ++ " statePair constructs UCTupleCon 2") (Just (UCTupleCon 2) `elem` map recognizeUnboxedDataCon spDcs)
            forM_ (spBnds ++ spScruts) $ \bt ->
                either (\e -> fail ("FAIL (" ++ label ++ ") statePair ConcreteRep failed: " ++ e)) (const (pure ())) (checkConcreteTypeRep bt)
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on statePair")

    -- 8. Negative control: negFamRep (a :: TYPE (MyRep b)) must fail closed!
    (vNegFam, _) <- maybe (fail ("FAIL (" ++ label ++ "): missing negFamRep")) pure (Map.lookup "negFamRep" binds)
    case splitSig (idType vNegFam) of
        ([_, aTv], _, _) -> case recognizeKindRep (tyVarKind aTv) of
            Left err -> assertBool (label ++ " negFamRep error prefix: " ++ err) ("unsupported RuntimeRep:" `isPrefixOf` err)
            Right rk -> fail ("FAIL (" ++ label ++ "): negFamRep unexpectedly recognized: " ++ show (rk == RKRuntimeRep))
        _ -> fail ("FAIL (" ++ label ++ "): unexpected signature on negFamRep")

    putStrLn ("PASS DepLevity (" ++ label ++ "): RuntimeRep/Levity/TYPE/CONSTRAINT/State# recognized, MyRep family rejected fail-closed")

main :: IO ()
main = do
    args <- getArgs
    (libdir, outBase, unboxedFile, levityFile) <- case args of
        [l, o, u, lv] -> pure (l, o, u, lv)
        _ -> fail "usage: test-unboxed-recognize LIBDIR OUT-PREFIX UNBOXED-FILE LEVITY-FILE"
    checkPureAlgebra
    checkUnboxedFixture "-O0" libdir (outBase ++ "-unboxed-O0") 0 False unboxedFile
    checkUnboxedFixture "-O2" libdir (outBase ++ "-unboxed-O2") 2 True unboxedFile
    checkLevityFixture "-O0" libdir (outBase ++ "-levity-O0") 0 False levityFile
    checkLevityFixture "-O2" libdir (outBase ++ "-levity-O2") 2 True levityFile
    putStrLn "PASS TestUnboxedRecognize: all checks passed"

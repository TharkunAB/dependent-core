{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Recognizer and constant-folding verification for "DHCore.DepImport.PrimOps".

Verifies:
  1. Exhaustive bijection and 'primOpSig' agreement across all 41 unary and 131
     binary recognized primops in 'allThePrimOps'.
  2. Exact recognition and boundary rejection for all 16 'ExtPrimTy' 'TyCon's
     and all 'Literal' forms across 32-bit and 64-bit platforms.
  3. Real GHC API compilation of @importer/examples/DepPrimOps.hs@ at @-O0@
     and @-O2@: every positive binding's types, literals, and primops are
     recognized, every negative-control binding's primop is rejected
     fail-closed, and concrete @fold*@ bindings evaluated with
     'evalPrimOp1'/'evalPrimOp2' match GHC @-O2@ constant-folded literals.
-}
module TestPrimOpsRecognize (main) where

import Control.Monad (forM_, unless, when)
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Prim.Ops (
    ArithOp (..),
    BitOp (..),
    BitWidth (..),
    CmpOp (..),
    ExtPrimLit (ELUnit),
    ExtPrimTy (..),
    PrimOp1 (..),
    PrimOp2 (..),
    evalPrimOp1,
    evalPrimOp2,
    extLitType,
    nullAddrLit,
    primOp1Arg,
    primOp1Res,
    primOp2Arg1,
    primOp2Arg2,
    primOp2Res,
 )
import DHCore.DepImport.PrimOps (
    platformNativeIntWidth,
    recognizeExtPrimId,
    recognizeExtPrimLit,
    recognizeExtPrimTy,
    recognizeExtPrimTyCon,
    recognizePrimOp1,
    recognizePrimOp2,
 )
import Data.ByteString.Char8 qualified as BS8
import Data.Either (isLeft)
import Data.List (isPrefixOf, nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import GHC (
    CoreModule (..),
    compileToCoreModule,
    compileToCoreSimplified,
    getSessionDynFlags,
    runGhc,
    setSessionDynFlags,
 )
import GHC.Builtin.PrimOps (PrimOp, allThePrimOps, primOpSig)
import GHC.Builtin.WiredIn.Prim (
    addrPrimTyCon,
    byteArrayPrimTyCon,
    charPrimTyCon,
    doublePrimTyCon,
    floatPrimTyCon,
    int16PrimTyCon,
    int32PrimTyCon,
    int64PrimTyCon,
    int8PrimTyCon,
    intPrimTyCon,
    word16PrimTyCon,
    word32PrimTyCon,
    word64PrimTyCon,
    word8PrimTyCon,
    wordPrimTyCon,
 )
import GHC.Builtin.WiredIn.Types (boolTyCon, liftedRepTy, unboxedUnitTyCon)
import GHC.Core qualified as Core
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.Type (coreView, splitFunTys)
import GHC.Data.FastString (fsLit)
import GHC.Driver.Session (DynFlags (..), GhcLink (NoLink), updOptLevel)
import GHC.Platform (Platform (..), PlatformWordSize (..))
import GHC.Types.Basic (FunctionOrData (IsData), TypeOrConstraint (TypeLike))
import GHC.Types.Id (Id, idType, isPrimOpId_maybe)
import GHC.Types.Literal (LitNumType (..), Literal (..))
import GHC.Types.Literal.Floating (
    LitFloatingType (..),
    doubleToLitFloating,
    floatToLitFloating,
 )
import GHC.Types.Name (getOccString)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)
import System.Environment (getArgs)

pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

assertBool :: String -> Bool -> IO ()
assertBool msg ok = unless ok (fail ("FAIL: " ++ msg))

-- | Exhaustively verify all 41 unary and 131 binary recognized primops against 'primOpSig'.
checkAllThePrimOps :: IO ()
checkAllThePrimOps = do
    let classify op = (op, recognizePrimOp1 op, recognizePrimOp2 op)
        results = map classify allThePrimOps
        unary = [(op, p1) | (op, Right p1, _) <- results]
        binary = [(op, p2) | (op, _, Right p2) <- results]
    forM_ results $ \(op, r1, r2) ->
        assertBool
            ("primop accepted by both unary and binary recognizers: " ++ pp op)
            (isLeft r1 || isLeft r2)
    forM_ unary $ \(op, p1) -> do
        let (tvs, args, res, _, _) = primOpSig op
        assertBool ("unary primop has type variables: " ++ pp op) (null tvs)
        case args of
            [a] -> do
                assertBool
                    ("unary arg mismatch for " ++ pp op ++ ": got " ++ show (recognizeExtPrimTy a) ++ ", expected " ++ show (primOp1Arg p1))
                    (recognizeExtPrimTy a == Just (primOp1Arg p1))
                assertBool
                    ("unary res mismatch for " ++ pp op ++ ": got " ++ show (recognizeExtPrimTy res) ++ ", expected " ++ show (primOp1Res p1))
                    (recognizeExtPrimTy res == Just (primOp1Res p1))
            _ -> fail ("FAIL: unary primop does not have arity 1: " ++ pp op)
    forM_ binary $ \(op, p2) -> do
        let (tvs, args, res, _, _) = primOpSig op
        assertBool ("binary primop has type variables: " ++ pp op) (null tvs)
        case args of
            [a1, a2] -> do
                assertBool
                    ("binary arg1 mismatch for " ++ pp op ++ ": got " ++ show (recognizeExtPrimTy a1) ++ ", expected " ++ show (primOp2Arg1 p2))
                    (recognizeExtPrimTy a1 == Just (primOp2Arg1 p2))
                assertBool
                    ("binary arg2 mismatch for " ++ pp op ++ ": got " ++ show (recognizeExtPrimTy a2) ++ ", expected " ++ show (primOp2Arg2 p2))
                    (recognizeExtPrimTy a2 == Just (primOp2Arg2 p2))
                assertBool
                    ("binary res mismatch for " ++ pp op ++ ": got " ++ show (recognizeExtPrimTy res) ++ ", expected " ++ show (primOp2Res p2))
                    (recognizeExtPrimTy res == Just (primOp2Res p2))
            _ -> fail ("FAIL: binary primop does not have arity 2: " ++ pp op)
    let allBitWidths = [W8, W16, W32, W64]
        allArith = [ArithAdd, ArithSub, ArithMul]
        allBit = [BitAnd, BitOr, BitXor]
        allCmp = [CmpEq, CmpNe, CmpLt, CmpLe, CmpGt, CmpGe]
        expectedUnary =
            [OpIntNeg, OpWordNot, OpInt2Word, OpWord2Int, OpOrd]
                ++ concatMap
                    (\w -> [OpIntSNeg w, OpIntToIntS w, OpIntSToInt w, OpIntSToWordS w, OpWordSNot w, OpWordToWordS w, OpWordSToWord w, OpWordSToIntS w])
                    allBitWidths
                ++ [OpFloatToWord32, OpWord32ToFloat, OpDoubleToWord64, OpWord64ToDouble]
        expectedBinary =
            map OpIntArith allArith
                ++ map OpIntCmp allCmp
                ++ map OpWordArith allArith
                ++ map OpWordBit allBit
                ++ map OpWordCmp allCmp
                ++ [OpIntSArith w a | w <- allBitWidths, a <- allArith]
                ++ [OpIntSCmp w c | w <- allBitWidths, c <- allCmp]
                ++ [OpWordSArith w a | w <- allBitWidths, a <- allArith]
                ++ [OpWordSBit w b | w <- allBitWidths, b <- allBit]
                ++ [OpWordSCmp w c | w <- allBitWidths, c <- allCmp]
                ++ map OpCharCmp allCmp
                ++ [OpAddrPlus, OpAddrMinus]
                ++ map OpAddrCmp allCmp
                ++ map OpFloatCmp allCmp
                ++ map OpDoubleCmp allCmp
        gotUnary = map snd unary
        gotBinary = map snd binary
    assertBool
        ("expected 41 unique unary primops, got " ++ show (length gotUnary) ++ " (" ++ show (length (nub gotUnary)) ++ " unique)")
        (length gotUnary == 41 && length (nub gotUnary) == 41 && all (`elem` gotUnary) expectedUnary)
    assertBool
        ("expected 131 unique binary primops, got " ++ show (length gotBinary) ++ " (" ++ show (length (nub gotBinary)) ++ " unique)")
        (length gotBinary == 131 && length (nub gotBinary) == 131 && all (`elem` gotBinary) expectedBinary)
    putStrLn
        ( "PASS allThePrimOps bijection: "
            ++ show (length gotUnary)
            ++ " unary + "
            ++ show (length gotBinary)
            ++ " binary = "
            ++ show (length gotUnary + length gotBinary)
            ++ " recognized, "
            ++ show (length allThePrimOps - length gotUnary - length gotBinary)
            ++ " rejected fail-closed"
        )

-- | Verify all 16 'ExtPrimTy' 'TyCon's and literal boundary/rejection rules.
checkTyConsAndLiterals :: Platform -> IO ()
checkTyConsAndLiterals platform = do
    let tyConPairs =
            [ (intPrimTyCon, EPInt)
            , (charPrimTyCon, EPChar)
            , (wordPrimTyCon, EPWord)
            , (floatPrimTyCon, EPFloat)
            , (doublePrimTyCon, EPDouble)
            , (byteArrayPrimTyCon, EPByteArray)
            , (unboxedUnitTyCon, EPUnit)
            , (addrPrimTyCon, EPAddr)
            , (int8PrimTyCon, EPInt8)
            , (int16PrimTyCon, EPInt16)
            , (int32PrimTyCon, EPInt32)
            , (int64PrimTyCon, EPInt64)
            , (word8PrimTyCon, EPWord8)
            , (word16PrimTyCon, EPWord16)
            , (word32PrimTyCon, EPWord32)
            , (word64PrimTyCon, EPWord64)
            ]
    forM_ tyConPairs $ \(tc, expected) ->
        assertBool
            ("TyCon mismatch for " ++ pp tc)
            (recognizeExtPrimTyCon tc == Just expected)
    assertBool "boolTyCon must not be recognized" (isNothing (recognizeExtPrimTyCon boolTyCon))
    let p32 = platform{platformWordSize = PW4}
        p64 = platform{platformWordSize = PW8}
    assertBool "PW4 -> Int32Bits" (platformNativeIntWidth p32 == Right Int32Bits)
    assertBool "PW8 -> Int64Bits" (platformNativeIntWidth p64 == Right Int64Bits)
    let expectOk p lit ty = case recognizeExtPrimLit p lit of
            Right v ->
                assertBool
                    ("literal type mismatch for " ++ pp lit ++ ": got " ++ show (extLitType v) ++ ", expected " ++ show ty)
                    (extLitType v == ty)
            Left err -> fail ("FAIL: expected literal accepted (" ++ pp lit ++ "): " ++ err)
        expectBad p lit pfx = case recognizeExtPrimLit p lit of
            Left err ->
                assertBool
                    ("unexpected literal rejection message for " ++ pp lit ++ ": " ++ err)
                    (pfx `isPrefixOf` err)
            Right v -> fail ("FAIL: expected literal rejected (" ++ pp lit ++ "), got " ++ show v)
    expectOk p32 (LitNumber LitNumInt (-2147483648)) EPInt
    expectOk p32 (LitNumber LitNumInt 2147483647) EPInt
    expectBad p32 (LitNumber LitNumInt 2147483648) "Int# literal outside target range:"
    expectBad p32 (LitNumber LitNumInt (-2147483649)) "Int# literal outside target range:"
    expectOk p64 (LitNumber LitNumInt (-9223372036854775808)) EPInt
    expectOk p64 (LitNumber LitNumInt 9223372036854775807) EPInt
    expectBad p64 (LitNumber LitNumInt 9223372036854775808) "Int# literal outside target range:"
    expectOk p32 (LitNumber LitNumWord 4294967295) EPWord
    expectBad p32 (LitNumber LitNumWord 4294967296) "Word# literal outside target range:"
    expectOk p64 (LitNumber LitNumWord 18446744073709551615) EPWord
    expectBad p64 (LitNumber LitNumWord (-1)) "Word# literal outside target range:"
    expectOk p64 (LitNumber LitNumBigNat (2 ^ (130 :: Int) + 5)) EPByteArray
    expectBad p64 (LitNumber LitNumBigNat (-1)) "negative BigNat# literal:"
    expectOk p64 (LitNumber LitNumInt8 (-128)) EPInt8
    expectOk p64 (LitNumber LitNumInt8 127) EPInt8
    expectBad p64 (LitNumber LitNumInt8 128) "Int8# literal outside range:"
    expectBad p64 (LitNumber LitNumInt8 (-129)) "Int8# literal outside range:"
    expectOk p64 (LitNumber LitNumInt16 (-32768)) EPInt16
    expectOk p64 (LitNumber LitNumInt16 32767) EPInt16
    expectBad p64 (LitNumber LitNumInt16 32768) "Int16# literal outside range:"
    expectOk p64 (LitNumber LitNumInt32 (-2147483648)) EPInt32
    expectOk p64 (LitNumber LitNumInt32 2147483647) EPInt32
    expectBad p64 (LitNumber LitNumInt32 2147483648) "Int32# literal outside range:"
    expectOk p64 (LitNumber LitNumInt64 (-9223372036854775808)) EPInt64
    expectOk p64 (LitNumber LitNumInt64 9223372036854775807) EPInt64
    expectBad p64 (LitNumber LitNumInt64 9223372036854775808) "Int64# literal outside range:"
    expectOk p64 (LitNumber LitNumWord8 0) EPWord8
    expectOk p64 (LitNumber LitNumWord8 255) EPWord8
    expectBad p64 (LitNumber LitNumWord8 256) "Word8# literal outside range:"
    expectOk p64 (LitNumber LitNumWord16 65535) EPWord16
    expectBad p64 (LitNumber LitNumWord16 65536) "Word16# literal outside range:"
    expectOk p64 (LitNumber LitNumWord32 4294967295) EPWord32
    expectBad p64 (LitNumber LitNumWord32 4294967296) "Word32# literal outside range:"
    expectOk p64 (LitNumber LitNumWord64 18446744073709551615) EPWord64
    expectBad p64 (LitNumber LitNumWord64 (-1)) "Word64# literal outside range:"
    expectOk p64 (LitChar 'λ') EPChar
    expectOk p64 (LitFloating LitFloat (floatToLitFloating (-0.0))) EPFloat
    expectOk p64 (LitFloating LitDouble (doubleToLitFloating 3.5)) EPDouble
    assertBool "LitNullAddr -> nullAddrLit" (recognizeExtPrimLit p64 LitNullAddr == Right nullAddrLit)
    expectBad p64 (LitString (BS8.pack "hello")) "unsupported symbolic string literal (LitString):"
    expectBad p64 (LitLabel (fsLit "sym") IsData) "unsupported linker label literal (LitLabel):"
    expectBad p64 (LitRubbish TypeLike liftedRepTy) "unsupported rubbish literal (LitRubbish):"
    putStrLn "PASS TyCon and Literal boundary + fail-closed checks"

-- | Collect all primop applications (primop + value args) and literals in a Core expression.
collectCorePrims :: Core.CoreExpr -> ([(PrimOp, [Core.CoreExpr])], [Literal])
collectCorePrims = go
  where
    go expr = case expr of
        Core.Lit l -> ([], [l])
        Core.Tick _ e -> go e
        Core.Cast e _ -> go e
        Core.Lam _ body -> go body
        Core.Let (Core.NonRec _ rhs) body -> combine [go rhs, go body]
        Core.Let (Core.Rec ps) body -> combine (map (go . snd) ps ++ [go body])
        Core.Case s _ _ alts -> combine (go s : [go rhs | Core.Alt _ _ rhs <- alts])
        Core.App{} ->
            let (hd, args) = Core.collectArgs expr
                valArgs = filter (not . Core.isTypeArg) args
                argRes = map go valArgs
             in case hd of
                    Core.Var v
                        | Just op <- isPrimOpId_maybe v ->
                            combine (([(op, valArgs)], []) : argRes)
                    _ -> combine (go hd : argRes)
        _ -> ([], [])
    combine xs = (concatMap fst xs, concatMap snd xs)

-- | Extract every primitive parameter and result type from a function signature.
sigTypes :: R.Type -> [R.Type]
sigTypes ty =
    let (_, args, res) = splitFunTys (unwrap ty)
     in map R.scaledThing args ++ [res]
  where
    unwrap t = maybe t unwrap (coreView t)

-- | Peel lambdas, ticks, casts, and trivial non-recursive lets around a single expression.
peelExpr :: Core.CoreExpr -> Core.CoreExpr
peelExpr (Core.Lam _ e) = peelExpr e
peelExpr (Core.Tick _ e) = peelExpr e
peelExpr (Core.Cast e _) = peelExpr e
peelExpr (Core.Let (Core.NonRec _ _) e) = peelExpr e
peelExpr e = e

-- | Compile a fixture file to Core at the given optimization level.
compileFixture :: FilePath -> FilePath -> Int -> Bool -> FilePath -> IO (Platform, Map.Map String (Id, Core.CoreExpr))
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
        byName = Map.fromList [(getOccString v, (v, rhs)) | (v, rhs) <- pairs]
    pure (targetPlatform flags1, byName)

-- | Verify real GHC Core from @DepPrimOps.hs@ at @-O0@ and @-O2@.
checkCompiledFixture :: FilePath -> FilePath -> FilePath -> IO ()
checkCompiledFixture libdir outBase file = do
    (platform, bindsO0) <- compileFixture libdir (outBase ++ "-O0") 0 False file
    checkTyConsAndLiterals platform
    (_, bindsO2) <- compileFixture libdir (outBase ++ "-O2") 2 True file
    w <- either (\e -> fail ("FAIL: platformNativeIntWidth: " ++ e)) pure (platformNativeIntWidth platform)

    -- 1. Positive parameterized bindings at -O0: every type, literal, and primop must be recognized.
    let posBindings = [entry | (nm, entry) <- Map.toList bindsO0, "pos" `isPrefixOf` nm]
    assertBool ("expected >= 18 pos* bindings, got " ++ show (length posBindings)) (length posBindings >= 18)
    posOpCount <-
        fmap sum $
            mapM
                ( \(v, rhs) -> do
                    let nm = getOccString v
                    forM_ (sigTypes (idType v)) $ \ty ->
                        assertBool
                            (nm ++ ": unrecognized signature type " ++ pp ty)
                            (case recognizeExtPrimTy ty of Just _ -> True; Nothing -> False)
                    let (ops, lits) = collectCorePrims rhs
                    forM_ lits $ \l -> case recognizeExtPrimLit platform l of
                        Right _ -> pure ()
                        Left err -> fail ("FAIL: " ++ nm ++ ": literal rejected: " ++ err)
                    forM_ ops $ \(op, args) -> case args of
                        [_] -> case recognizePrimOp1 op of
                            Right _ -> pure ()
                            Left err -> fail ("FAIL: " ++ nm ++ ": unary primop rejected: " ++ err)
                        [_, _] -> case recognizePrimOp2 op of
                            Right _ -> pure ()
                            Left err -> fail ("FAIL: " ++ nm ++ ": binary primop rejected: " ++ err)
                        _ -> fail ("FAIL: " ++ nm ++ ": unexpected arity " ++ show (length args) ++ " for " ++ pp op)
                    pure (length ops)
                )
                posBindings
    assertBool ("expected >= 90 positive primop apps in pos* bindings, got " ++ show posOpCount) (posOpCount >= 90)
    putStrLn ("PASS positive GHC Core bindings (-O0): " ++ show (length posBindings) ++ " bindings, " ++ show posOpCount ++ " primop applications recognized")
    (_, unitRhs) <- maybe (fail "FAIL: missing posUnitVal binding") pure (Map.lookup "posUnitVal" bindsO0)
    case peelExpr unitRhs of
        Core.Var v ->
            assertBool
                "posUnitVal must recognize (# #) as ELUnit"
                (recognizeExtPrimId v == Just ELUnit)
        other -> fail ("FAIL: expected (# #) variable in posUnitVal, got " ++ pp other)

    -- 2. Negative-control bindings at -O0: every primop must be rejected fail-closed with expected prefix.
    let negExpected =
            [ ("negQuotInt", "excluded partial division/remainder primop:")
            , ("negRemInt", "excluded partial division/remainder primop:")
            , ("negQuotWord", "excluded partial division/remainder primop:")
            , ("negRemWord", "excluded partial division/remainder primop:")
            , ("negQuotInt8", "excluded partial division/remainder primop:")
            , ("negRemAddr", "excluded partial division/remainder primop:")
            , ("negChr", "excluded partial unary primop: chr#")
            , ("negShiftInt", "excluded unchecked shift primop:")
            , ("negShiftWord", "excluded unchecked shift primop:")
            , ("negShiftWord32", "excluded unchecked shift primop:")
            , ("negShiftInt16", "excluded unchecked shift primop:")
            , ("negFloatAdd", "excluded floating-point arithmetic primop:")
            , ("negDoubleAdd", "excluded floating-point arithmetic primop:")
            , ("negDoubleNeg", "excluded floating-point unary primop:")
            , ("negAddrToInt", "excluded address-integer cast primop:")
            ]
    forM_ negExpected $ \(nm, pfx) -> do
        (_, rhs) <- maybe (fail ("FAIL: missing negative binding " ++ nm)) pure (Map.lookup nm bindsO0)
        let (ops, _) = collectCorePrims rhs
        (op, args) <- case ops of
            [single] -> pure single
            _ -> fail ("FAIL: expected exactly 1 primop in " ++ nm ++ ", got " ++ show (length ops))
        let checkRes = case args of
                [_] -> recognizePrimOp1 op >> Right ()
                [_, _] -> recognizePrimOp2 op >> Right ()
                _ -> Left ("unexpected arity " ++ show (length args))
        case checkRes of
            Right () -> fail ("FAIL: negative binding " ++ nm ++ " (" ++ pp op ++ ") was unexpectedly accepted")
            Left err ->
                assertBool
                    (nm ++ ": expected prefix " ++ show pfx ++ ", got " ++ show err)
                    (pfx `isPrefixOf` err)
        assertBool (nm ++ ": must fail both recognizers") (isLeft (recognizePrimOp1 op) && isLeft (recognizePrimOp2 op))
    putStrLn ("PASS negative GHC Core controls (-O0): " ++ show (length negExpected) ++ "/" ++ show (length negExpected) ++ " partial/unchecked primops rejected fail-closed")

    -- 3. Concrete constant-folding cross-check: -O0 desugared PrimOp + Literals -> evalPrimOp1/2 vs -O2 GHC Core!
    let foldNames = [nm | nm <- Map.keys bindsO0, "fold" `isPrefixOf` nm]
    assertBool ("expected >= 40 fold* bindings, got " ++ show (length foldNames)) (length foldNames >= 40)
    foldedMatches <-
        fmap sum $
            mapM
                ( \nm -> do
                    (_, rhs0) <- maybe (fail ("FAIL: missing -O0 " ++ nm)) pure (Map.lookup nm bindsO0)
                    (_, rhs2) <- maybe (fail ("FAIL: missing -O2 " ++ nm)) pure (Map.lookup nm bindsO2)
                    let (hd0, args0) = Core.collectArgs (peelExpr rhs0)
                        valArgs0 = filter (not . Core.isTypeArg) args0
                    evalRes <- case hd0 of
                        Core.Var v | Just op <- isPrimOpId_maybe v -> case valArgs0 of
                            [a] -> do
                                p1 <- either (\e -> fail ("FAIL: " ++ nm ++ ": " ++ e)) pure (recognizePrimOp1 op)
                                litA <- extractLit nm platform a
                                case evalPrimOp1 w p1 litA of
                                    Just out -> do
                                        assertBool (nm ++ ": result type mismatch") (extLitType out == primOp1Res p1)
                                        pure out
                                    Nothing -> fail ("FAIL: " ++ nm ++ ": evalPrimOp1 returned Nothing for " ++ show (p1, litA))
                            [a, b] -> do
                                p2 <- either (\e -> fail ("FAIL: " ++ nm ++ ": " ++ e)) pure (recognizePrimOp2 op)
                                litA <- extractLit nm platform a
                                litB <- extractLit nm platform b
                                case evalPrimOp2 w p2 litA litB of
                                    Just out -> do
                                        assertBool (nm ++ ": result type mismatch") (extLitType out == primOp2Res p2)
                                        pure out
                                    Nothing -> fail ("FAIL: " ++ nm ++ ": evalPrimOp2 returned Nothing for " ++ show (p2, litA, litB))
                            _ -> fail ("FAIL: " ++ nm ++ ": unexpected arg count at -O0: " ++ show (length valArgs0))
                        _ -> fail ("FAIL: " ++ nm ++ ": -O0 RHS is not a primop application: " ++ pp rhs0)
                    case peelExpr rhs2 of
                        Core.Lit lit2 -> do
                            ghcRes <- either (\e -> fail ("FAIL: " ++ nm ++ " -O2 lit: " ++ e)) pure (recognizeExtPrimLit platform lit2)
                            assertBool
                                (nm ++ ": evalPrimOp disagreed with GHC -O2 fold: eval=" ++ show evalRes ++ " vs ghc=" ++ show ghcRes)
                                (evalRes == ghcRes)
                            pure (1 :: Int)
                        Core.Var v | Just ghcRes <- recognizeExtPrimId v -> do
                            assertBool
                                (nm ++ ": evalPrimOp disagreed with GHC -O2 wired id: eval=" ++ show evalRes ++ " vs ghc=" ++ show ghcRes)
                                (evalRes == ghcRes)
                            pure (1 :: Int)
                        _ ->
                            -- Some primops (for example bit casts on certain targets) may stay un-folded at -O2;
                            -- still verify the -O2 residual only uses recognized ops and literals.
                            let (ops2, lits2) = collectCorePrims rhs2
                             in do
                                    when (null ops2) $ fail ("FAIL: " ++ nm ++ ": unexpected -O2 RHS: " ++ pp rhs2)
                                    forM_ lits2 $ \l -> case recognizeExtPrimLit platform l of
                                        Right _ -> pure ()
                                        Left err -> fail ("FAIL: " ++ nm ++ " -O2 residual lit: " ++ err)
                                    forM_ ops2 $ \(op2, as2) -> case as2 of
                                        [_] -> either (\e -> fail ("FAIL: " ++ nm ++ " -O2 residual op1: " ++ e)) (const (pure ())) (recognizePrimOp1 op2)
                                        [_, _] -> either (\e -> fail ("FAIL: " ++ nm ++ " -O2 residual op2: " ++ e)) (const (pure ())) (recognizePrimOp2 op2)
                                        _ -> fail ("FAIL: " ++ nm ++ " -O2 residual arity: " ++ show (length as2))
                                    pure 0
                )
                foldNames
    assertBool
        ("expected >= 35 GHC -O2 constant-folded exact matches, got " ++ show foldedMatches ++ "/" ++ show (length foldNames))
        (foldedMatches >= 35)
    putStrLn
        ( "PASS constant-folding cross-check (-O0 eval vs -O2 GHC): "
            ++ show foldedMatches
            ++ "/"
            ++ show (length foldNames)
            ++ " GHC-folded exact matches, "
            ++ show (length foldNames)
            ++ "/"
            ++ show (length foldNames)
            ++ " total evaluated"
        )
  where
    extractLit nm platform e = case peelExpr e of
        Core.Lit l -> either (\err -> fail ("FAIL: " ++ nm ++ ": " ++ err)) pure (recognizeExtPrimLit platform l)
        Core.Var v | Just lit <- recognizeExtPrimId v -> pure lit
        other -> fail ("FAIL: " ++ nm ++ ": expected literal operand at -O0, got " ++ pp other)

main :: IO ()
main = do
    args <- getArgs
    (libdir, outBase, file) <- case args of
        [l, o, f] -> pure (l, o, f)
        _ -> fail "usage: test-primops-recognize LIBDIR OUT-PREFIX FIXTURE-FILE"
    checkAllThePrimOps
    checkCompiledFixture libdir outBase file
    putStrLn "PASS TestPrimOpsRecognize: all checks passed"

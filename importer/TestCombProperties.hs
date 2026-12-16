{-# OPTIONS_GHC -Wall -Werror #-}

-- | Compare checked Core compilation with an independent Boolean interpreter.
module TestCombProperties (main) where

import Control.Exception (bracket)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.Dep.Comb (compileMhs)
import DHCore.Dep.EraseThm.Step (RTerm (..), evalRTerm)
import DHCore.Dep.Force (derivSize)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), Signed (..))
import DHCore.Dep.Sig (Con (..), Decl (..), Sig, Slot (..))
import DHCore.Dep.Syntax (Expr (..), IntWidth (..), SlotTag (..), TermMode (..), Ty (..), liftedRepTy)
import DHCoreHost.BLC (
    SuperoptEntryResult (serSuperoptBLC),
    encodeBLCString,
    parseBLCString,
    readBLCBool,
    rtermToBLC,
    superoptCheckedEntry,
 )
import DHCoreHost.CheckedEnv (CheckOutcome (..), CheckedEnv, checkAndExtendEnv, initCheckedEnv)
import DHCoreHost.Combinators (CombModule (..), compileCheckedEntry, compileCheckedEntryWithLowering, fromKernelCombTerm, readCombBool)
import DHCoreHost.OHS (
    DeclKey (..),
    GlobalKey (..),
    OhsBinding (..),
    OhsDeclEntry (..),
    OhsModule (..),
    OhsStatus (..),
    ohsVersion,
    stampOhsAbiHashes,
    writeOhsFile,
    zeroFingerprint,
 )
import DHCoreHost.Traverse (toNat)
import Data.List (elemIndex, isInfixOf)
import Data.Nat.Dependent (Nat (..))
import System.Directory (getTemporaryDirectory, removeFile)
import System.Environment (getExecutablePath)
import System.Exit (ExitCode (..))
import System.FilePath (takeDirectory, (</>))
import System.IO (hClose, openBinaryTempFile)
import System.Process (readProcessWithExitCode)
import Test.Tasty (defaultMain, testGroup)
import Test.Tasty.QuickCheck
import TestPrimProperties (primProperties)

-- | Terms in a terminating language with named Boolean bindings.
data Term
    = Boolean Bool
    | Use Int
    | If Term Term Term
    | Let Int Term Term
    | Apply Int Term Term -- Apply an anonymous function to one argument.
    | Split Int Int Term Term Term -- Bind the two fields of a pair.
    | SumCase Int Term [(Int, Term)] -- Tag, payload and branches with one binder each.
    deriving (Show)

-- | Evaluate terms with ordinary lexical bindings. Use Nothing for a free name.
interpret :: [(Int, Bool)] -> Term -> Maybe Bool
interpret _ (Boolean b) = Just b
interpret env (Use name) = lookup name env
interpret env (If test yes no) = do
    cond <- interpret env test
    interpret env (if cond then yes else no)
interpret env (Let name rhs body) = do
    v <- interpret env rhs
    interpret ((name, v) : env) body
interpret env (Apply name arg body) = interpret env (Let name arg body)
interpret env (Split x y left right body) = do
    a <- interpret env left
    b <- interpret env right
    interpret ((x, a) : (y, b) : env) body
interpret env (SumCase tag payload arms) = do
    v <- interpret env payload
    case drop tag arms of
        (name, body) : _ -> interpret ((name, v) : env) body
        [] -> Nothing

sig :: Sig
sig = [MkDecl [] [MkCon [], MkCon []], MkDecl [] [MkCon [SField TMultMany boolTy, SField TMultMany boolTy]]]

boolTy :: Ty
boolTy = TCon Zero

boolCon :: Bool -> Expr
boolCon b = ECon Zero (if b then Succ Zero else Zero) [] [] [] [] []

-- | Translate names in lexical order to Core's de Bruijn indices.
toCore :: [Int] -> Term -> Maybe Expr
toCore _ (Boolean b) = Just (boolCon b)
toCore scope (Use name) = EVar . toNat <$> elemIndex name scope
toCore scope (If test yes no) = do
    scrut <- toCore scope test
    falseArm <- toCore scope no
    trueArm <- toCore scope yes
    pure (ECase TMultMany scrut boolTy [falseArm, trueArm])
toCore scope (Let name rhs body) =
    ELet TMultMany boolTy <$> toCore scope rhs <*> toCore (name : scope) body
toCore scope (Apply name arg body) =
    EApp <$> (ELam ModeP TMultMany boolTy <$> toCore (name : scope) body) <*> toCore scope arg
toCore scope (Split x y left right body) = do
    a <- toCore scope left
    b <- toCore scope right
    arm <- toCore (y : x : scope) body
    let pair = ECon (Succ Zero) Zero [] [TagTm, TagTm] [] [] [a, b]
        bindFields = ELam ModeP TMultMany boolTy (ELam ModeP TMultMany boolTy arm)
    pure (ECase TMultMany pair boolTy [bindFields])
toCore scope (SumCase tag payload arms) = do
    field <- toCore scope payload
    handlers <- traverse (\(name, body) -> ELam ModeP TMultMany boolTy <$> toCore (name : scope) body) arms
    let n = length arms
        injected = EUSum (replicate n liftedRepTy) (replicate n boolTy) (toNat tag) field
    pure (ECaseUSum injected boolTy handlers)

-- | Generate closed terms. Divide the budget before adding subterms.
genTerm :: [Int] -> Int -> Gen Term
genTerm scope budget
    | budget <= 0 = leaf
    | otherwise =
        frequency
            [ (2, leaf)
            , (3, If <$> third scope <*> third scope <*> third scope)
            , (2, Let next <$> half scope <*> half (next : scope))
            , (2, Apply next <$> half scope <*> half (next : scope))
            ,
                ( 2
                , Split next (next + 1)
                    <$> third scope
                    <*> third scope
                    <*> frequency [(2, elements [Use next, Use (next + 1)]), (3, third (next + 1 : next : scope))]
                )
            ]
  where
    next = length scope
    leaf = oneof ((Boolean <$> arbitrary) : [elements (map Use scope) | not (null scope)])
    half names = genTerm names (budget `div` 2)
    third names = genTerm names (budget `div` 3)

-- | Shrink subterms in their current scope. Drop a binder only with its body.
shrinkTerm :: Term -> [Term]
shrinkTerm (Boolean True) = [Boolean False]
shrinkTerm (Boolean False) = []
shrinkTerm (Use _) = [Boolean False, Boolean True]
shrinkTerm (If test yes no) =
    [test, yes, no]
        ++ [If t yes no | t <- shrinkTerm test]
        ++ [If test t no | t <- shrinkTerm yes]
        ++ [If test yes t | t <- shrinkTerm no]
shrinkTerm (Let name rhs body) =
    rhs : [Let name t body | t <- shrinkTerm rhs] ++ [Let name rhs t | t <- shrinkTerm body]
shrinkTerm (Apply name arg body) =
    arg : [Apply name t body | t <- shrinkTerm arg] ++ [Apply name arg t | t <- shrinkTerm body]
shrinkTerm (Split x y left right body) =
    [left, right]
        ++ [Split x y t right body | t <- shrinkTerm left]
        ++ [Split x y left t body | t <- shrinkTerm right]
        ++ [Split x y left right t | t <- shrinkTerm body]
shrinkTerm (SumCase tag payload arms) =
    [SumCase tag field arms | field <- shrinkTerm payload]
        ++ [ SumCase tag payload (take i arms ++ ((name, arm) : drop (i + 1) arms))
           | (i, (name, body)) <- zip [0 ..] arms
           , arm <- shrinkTerm body
           ]

-- | Generate a sum case with several well-typed branches and room for captures.
genSumCase :: [Int] -> Int -> Gen Term
genSumCase scope budget = do
    arity <- chooseInt (2, 5)
    tag <- chooseInt (0, arity - 1)
    payload <- subterm scope
    arms <- vectorOf arity ((,) binder <$> subterm (binder : scope))
    pure (SumCase tag payload arms)
  where
    binder = length scope
    subterm names =
        frequency $
            [(3, genTerm names (budget `div` 3))]
                ++ [(3, elements (map Use names)) | not (null names)]
                ++ [(2, genSumCase names (budget `div` 3)) | budget > 2]

-- | Admit the exact expression to the checked environment used by the tools.
checkedEntry :: Expr -> Either String CheckedEnv
checkedEntry expr = do
    env <- initCheckedEnv True False False sig
    case checkAndExtendEnv env "entry" OhsVerified boolTy expr of
        CheckPassed checked _ _ -> Right checked
        CheckFailed _ why -> Left why
        CheckScopeError why -> Left why

fuel :: Int
fuel = 10000

propCompilation :: Property
propCompilation =
    checkCoverage $
        forAllShrink (sized (genTerm [] . max 1 . min 18)) shrinkTerm $ \term ->
            case interpret [] term of
                Just expected ->
                    cover 20 expected "True"
                        . cover 20 (not expected) "False"
                        . cover 12 (case term of If{} -> True; _ -> False) "Boolean case"
                        . cover 10 (case term of Let{} -> True; _ -> False) "let"
                        . cover 10 (case term of Apply{} -> True; _ -> False) "lambda application"
                        . cover 10 (case term of Split{} -> True; _ -> False) "pair elimination"
                        $ checkResult term expected
                Nothing -> counterexample "generated an open term" False

-- | Distinguish the two fields and the inner and outer lexical bindings.
propBindingOrder :: Property
propBindingOrder =
    once $
        conjoin
            [ checkResult (Split 0 1 (Boolean False) (Boolean True) (Use 0)) False
            , checkResult (Split 0 1 (Boolean False) (Boolean True) (Use 1)) True
            , checkResult (Let 0 (Boolean False) (Apply 0 (Boolean True) (Use 0))) True
            , checkResult (Let 0 (Boolean False) (Apply 1 (Boolean True) (Use 0))) False
            ]

-- | Require both executable targets to return the same Boolean.
checkResult :: Term -> Bool -> Property
checkResult term expected =
    counterexample (show term) $ case toCore [] term of
        Just expr ->
            conjoin
                [ counterexample "checked MicroHs combinators" $
                    checkedCombinators expr === Right (Just expected)
                , counterexample "checked superoptimized BLC after serialization" $
                    checkedBLC expr === Right (Just expected)
                ]
        Nothing -> counterexample "generated an open term" False
  where
    checkedCombinators expr = case checkClosed sig expr of
        Just (Checked _ _ typing) | derivSize typing > 0 -> do
            comb <- fromKernelCombTerm (compileMhs sig expr)
            fst <$> readCombBool fuel (CombModule "entry" [("entry", comb)])
        _ -> Left "the kernel rejected the generated term"
    checkedBLC expr = do
        env <- checkedEntry expr
        result <- superoptCheckedEntry env "entry"
        blc <- parseBLCString (encodeBLCString (serSuperoptBLC result))
        fst <$> readBLCBool fuel blc

-- | Compare the unchanged runtime erasure and both host encoders with named evaluation.
propUnboxedSums :: Property
propUnboxedSums =
    checkCoverage $
        forAllShrink genProbe shrinkCase $ \(outer, sumCase) ->
            let env = [(0, outer)]
                term = Let 0 (Boolean outer) sumCase
             in case (sumCase, interpret [] term) of
                    (SumCase tag payload arms, Just expected) ->
                        let arity = length arms
                            nestedCapture = captures payload || any (captures . snd) arms
                            distinguishes = case interpret env payload of
                                Nothing -> False
                                Just v ->
                                    or
                                        [ interpret ((name, v) : env) body == Just (not expected)
                                        | (i, (name, body)) <- zip [0 ..] arms
                                        , i /= tag
                                        ]
                         in foldr (coverArity arity tag) id [2 .. 5]
                                . cover 22 expected "True"
                                . cover 22 (not expected) "False"
                                . cover 18 (tag == arity - 1) "last constructor"
                                . cover 20 (case payload of Use 0 -> True; _ -> False) "captured payload"
                                . cover 12 nestedCapture "nested sum with captured payload"
                                . cover 28 distinguishes "different alternative result"
                                $ execute term expected
                    _ -> counterexample "generated an invalid sum case" False
  where
    genProbe = sized (\size -> (,) <$> arbitrary <*> genSumCase [0] (max 3 (min 12 size)))
    shrinkCase (outer, term) = [(b, term) | b <- shrink outer] ++ [(outer, t) | t <- shrinkTerm term]
    coverArity arity tag n rest =
        cover 14 (arity == n) ("arity " ++ show n)
            . cover 3 (arity == n && tag == n - 1) ("last tag at arity " ++ show n)
            . rest
    captures (SumCase _ (Use _) _) = True
    captures _ = False
    execute term expected = case compileCase term of
        Left why -> counterexample why False
        Right (comb, reference, lowering) ->
            let expectedRuntime = RCon (Succ Zero) (if expected then Succ Zero else Zero) [] []
             in conjoin
                    [ counterexample "original erased reference" $ evalRTerm (toNat fuel) reference === Just expectedRuntime
                    , counterexample "host combinators" $ (fst <$> readCombBool fuel comb) === Right (Just expected)
                    , counterexample "serialized BLC" $ readBLC lowering === Right (Just expected)
                    ]
    compileCase term = do
        expr <- maybe (Left "generated an open term") Right (toCore [] term)
        checked <- checkedEntry expr
        compileCheckedEntryWithLowering checked "entry"
    readBLC lowering = do
        code <- rtermToBLC sig lowering
        decoded <- parseBLCString (encodeBLCString code)
        fst <$> readBLCBool fuel decoded

{- | The literal-free backends must reject a checked literal case. The host
combinator backend supports the same input and must select the correct arm.
-}
literalCase :: Bool -> Expr
literalCase matches =
    ECaseLit (ELit scrut) boolTy [key] [boolCon True] (boolCon False)
  where
    key = LInt (Nonnegative BZero)
    scrut = if matches then key else LInt (Nonnegative (B1 BZero))

propLiteralBoundary :: Bool -> Property
propLiteralBoundary matches = case checkedEntry (literalCase matches) of
    Left why -> counterexample ("kernel rejected the literal case: " ++ why) False
    Right env ->
        conjoin
            [ case superoptCheckedEntry env "entry" of
                Left why -> counterexample why ("literal-free PureRTerm fragment" `isInfixOf` why)
                Right result ->
                    counterexample ("superoptimizer emitted " ++ encodeBLCString (serSuperoptBLC result) ++ " for a literal case") False
            , counterexample "host combinators" $
                ( do
                    (comb, _) <- compileCheckedEntry env "entry"
                    fst <$> readCombBool fuel comb
                )
                    === Right (Just matches)
            ]

-- | Exercise all flag combinations against the same serialized checked input.
propCliBoundary :: FilePath -> Property
propCliBoundary cli = once . ioProperty $ do
    tmp <- getTemporaryDirectory
    bracket
        ( do
            (path, handle) <- openBinaryTempFile tmp "dhcore-literal-case.ohs"
            hClose handle
            pure path
        )
        removeFile
        ( \path -> do
            either fail (writeOhsFile path) artifact
            host <- run path ["--format", "eval"]
            let variants = [["--verified"], ["--superopt"], ["--verified", "--superopt"]]
            rejected <- mapM (run path . (++ ["--cert", "blc-opt", "--format", "blc-opt"])) variants
            pure
                $ conjoin
                $ counterexample (show host) (case host of (ExitSuccess, out, _) -> "Scott Bool=True" `isInfixOf` out; _ -> False)
                    : zipWith
                        ( \flags (status, out, err) ->
                            counterexample (unwords flags ++ "\n" ++ out ++ err) $
                                status /= ExitSuccess && null out && "literal-free PureRTerm fragment" `isInfixOf` err
                        )
                        variants
                        rejected
        )
  where
    run path flags = readProcessWithExitCode cli (flags ++ ["--entry", "entry", path]) ""
    artifact =
        stampOhsAbiHashes
            OhsModule
                { ohsFileVersion = ohsVersion
                , ohsTargetWidth = Just Int64Bits
                , ohsModuleName = "LiteralCase"
                , ohsOptLevel = 0
                , ohsSafeMode = "None"
                , ohsImportModules = []
                , ohsDecls = [DeclDef (DKTyCon "LiteralCase" "Bool" []) (MkDecl [] [MkCon [], MkCon []]) zeroFingerprint]
                , ohsGlobalImports = []
                , ohsBindings =
                    [OhsBinding "entry" (GKBinding "LiteralCase" "entry") OhsVerified (Just boolTy) (Just (literalCase True)) "" zeroFingerprint Nothing]
                , ohsKernelChecked = False
                }

main :: IO ()
main = do
    self <- getExecutablePath
    defaultMain $
        testGroup
            "Checked executable translation"
            [ testProperty "independent Boolean interpretation" propCompilation
            , testProperty "field and lexical binder order" propBindingOrder
            , testProperty "unboxed sum arity and captures" propUnboxedSums
            , testProperty "literal case boundary" (once (conjoin (map propLiteralBoundary [False, True])))
            , testProperty "literal case CLI flags" (propCliBoundary (takeDirectory self </> "dhcore-comb"))
            , primProperties
            ]

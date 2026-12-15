{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Admit the header of a portable registry without making its rows executable.
module DHCoreHost.FamilyRegistry.Header (
    HeaderPrimitives (..),
    defaultHeaderPrimitives,
    RegisteredResult (..),
    ResolvedHead (..),
    RegisteredRegistry,
    validateRegisteredRegistry,
    readRegisteredRegistry,
    registeredSource,
    registeredParameters,
    registeredResult,
    registeredToken,
    resultTypeHeads,
    lowerResultType,
) where

import Control.Monad (unless)
import DHCore.Dep.Family.RegistryToken (RegistryToken (RegistryToken))
import DHCore.Dep.Syntax (
    Expr (EMatch),
    Kind (KFun),
    MatchFlag (Matchable, Unmatchable),
    TermMode (ModeP),
    Ty (TApp, TCon, TFam, TMultMany, TTm, TVar),
    kType,
    kVal,
    shiftKind,
    tArrLifted,
 )
import DHCoreHost.FamilyRegistry qualified as R
import DHCoreHost.FamilyRegistry.Code (registryCode)
import DHCoreHost.Traverse (kindRefs)
import Data.IntSet qualified as IntSet
import Data.Nat.Dependent (Nat (Succ, Zero))

-- | Nominal keys for the wired-in metadata read from the canonical environment.
data HeaderPrimitives = HeaderPrimitives
    { matchableKey :: !R.NameKey
    , unmatchableKey :: !R.NameKey
    , manyKey :: !R.NameKey
    }
    deriving (Eq, Show)

-- | Standard wired-in primitive keys from @ghc-internal:GHC.Internal.Types@.
defaultHeaderPrimitives :: HeaderPrimitives
defaultHeaderPrimitives =
    HeaderPrimitives (builtin "Matchable") (builtin "Unmatchable") (builtin "Many")
  where
    builtin = R.NameKey R.DataName "ghc-internal" "GHC.Internal.Types"

-- | Result classification of a validated registered family header.
data RegisteredResult
    = -- | Returns lifted @Type@ or @Constraint@ and lowers to 'MkFamilyDecl'.
      RegLiftedResult
    | -- | Returns a value-kinded index type and lowers to 'MkIdxFamilyDecl'.
      RegIdxResult !R.RegistryType
    deriving (Eq, Show)

-- | Resolution of an external type head in local signature coordinates.
data ResolvedHead
    = ResolvedTyCon !Nat
    | ResolvedFamily !Nat
    deriving (Eq, Show)

-- | A complete registry validated for syntax and closed intrinsic header kinds.
data RegisteredRegistry = RegisteredRegistry !R.Registry ![Kind] !RegisteredResult
    deriving (Eq, Show)

-- | Return the untouched source registry.
registeredSource :: RegisteredRegistry -> R.Registry
registeredSource (RegisteredRegistry source _ _) = source

-- | Return the parameter telescope obtained from the native header.
registeredParameters :: RegisteredRegistry -> [Kind]
registeredParameters (RegisteredRegistry _ params _) = params

-- | Return the lowered result classification obtained from the native header.
registeredResult :: RegisteredRegistry -> RegisteredResult
registeredResult (RegisteredRegistry _ _ result) = result

{- | Validate the syntax, scope, roles, and closed intrinsic parameter kinds
of a portable registry without minting a 'LinkedRegistryToken'.
-}
validateRegisteredRegistry :: HeaderPrimitives -> R.Registry -> Either String RegisteredRegistry
validateRegisteredRegistry primitives registry = do
    validatePrimitives primitives
    R.validateRegistry registry
    let roles = R.registryRoles registry
    unless (not (null (R.registryRows registry)) && all (== R.Nominal) roles) (Left "expected a registered nominal family")
    (params, result) <- parameterKinds primitives (length roles) (R.registryKind registry)
    unless (all (IntSet.null . kindRefs) params) (Left "registered neutral header must not reference signature declarations")
    pure (RegisteredRegistry registry params result)

-- | Parse a portable registry string, compare against an external reference, and lower its header.
readRegisteredRegistry :: HeaderPrimitives -> R.Registry -> String -> Either String RegisteredRegistry
readRegisteredRegistry primitives reference encoded = do
    registry <- R.readRegistry reference encoded
    validateRegisteredRegistry primitives registry

-- | Keep the exact name table beside the compact code until the linker verifies it.
registeredToken :: RegisteredRegistry -> Either String ([R.NameKey], RegistryToken)
registeredToken (RegisteredRegistry source params _) = do
    (names, code) <- registryCode source
    pure (names, RegistryToken (map natural code) params)

-- | Return every external type head referenced by an index-valued result type.
resultTypeHeads :: RegisteredResult -> [R.NameKey]
resultTypeHeads RegLiftedResult = []
resultTypeHeads (RegIdxResult res) = collect res
  where
    collect (R.Bound _) = []
    collect (R.App f x) = collect f ++ collect x
    collect (R.Head key args) = key : concatMap collect args
    collect (R.Fun _ _ _ dom cod) = collect dom ++ collect cod
    collect _ = []

-- | Lower a validated index result type into kernel 'Ty' syntax.
lowerResultType ::
    HeaderPrimitives ->
    (R.NameKey -> Either String ResolvedHead) ->
    R.RegistryType ->
    Either String Ty
lowerResultType p resolve = go
  where
    go (R.Bound pos)
        | pos >= 0 = pure (TVar (natural pos))
        | otherwise = Left "negative binder in registered result type"
    go (R.App f x) = TApp <$> go f <*> go x
    go (R.Head key args) = do
        headRef <- resolve key
        args' <- traverse go args
        pure $ case headRef of
            ResolvedTyCon d -> foldl TApp (TCon d) args'
            ResolvedFamily d -> TFam d args'
    go (R.Fun flag matchability multiplicity dom cod) = do
        m <- ordinaryArrow p flag matchability multiplicity
        tArrLifted ModeP m TMultMany <$> go dom <*> go cod
    go _ = Left "unsupported registered family result type"

-- | Verify that each configured primitive occupies its declared wired role.
validatePrimitives :: HeaderPrimitives -> Either String ()
validatePrimitives p = case matchableKey p of
    R.NameKey R.DataName unit modName "Matchable"
        | not (null unit)
        , modName == "GHC.Internal.Types"
        , unmatchableKey p == R.NameKey R.DataName unit modName "Unmatchable"
        , manyKey p == R.NameKey R.DataName unit modName "Many" ->
            pure ()
    _ -> Left "incompatible wired registry keys"

{- | Lower a closed header, with one artificial binder per anonymous arrow.
Shifting an anonymous arrow increments binder indices in both the remaining
parameter kinds and any index result type that refers outside those parameters.
-}
parameterKinds :: HeaderPrimitives -> Int -> R.RegistryType -> Either String ([Kind], RegisteredResult)
parameterKinds _ 0 R.Lifted = pure ([], RegLiftedResult)
parameterKinds _ 0 R.Constraint = pure ([], RegLiftedResult)
parameterKinds p 0 res = do
    checkIndexResult p res
    pure ([], RegIdxResult res)
parameterKinds p arity header
    | arity > 0 = case header of
        R.Forall quant matchability domain result -> do
            unless (programmatic quant) (Left "logical binder in registry header")
            _ <- matchFlag p matchability
            k <- domainKind p domain
            (restKs, restRes) <- parameterKinds p (arity - 1) result
            pure (k : restKs, restRes)
        R.Fun flag matchability multiplicity domain result -> do
            _ <- ordinaryArrow p flag matchability multiplicity
            k <- domainKind p domain
            (restKs, restRes) <- parameterKinds p (arity - 1) result
            pure
                ( k : insertArrowBinder Zero restKs
                , shiftRegisteredResult (length restKs) restRes
                )
        _ -> Left "unsupported family parameter"
    | otherwise = Left "unexpected family result"

-- | Validate that an arity-zero index result type lowers cleanly once heads resolve.
checkIndexResult :: HeaderPrimitives -> R.RegistryType -> Either String ()
checkIndexResult p = go
  where
    go (R.Bound pos)
        | pos >= 0 = pure ()
        | otherwise = Left "negative binder in registered result type"
    go (R.App f x) = go f >> go x
    go (R.Head (R.NameKey R.TypeName _ _ _) args) = mapM_ go args
    go (R.Fun flag matchability multiplicity dom cod) = do
        _ <- ordinaryArrow p flag matchability multiplicity
        go dom
        go cod
    go _ = Left "unexpected family result"

-- | Shift every bound variable at or above @cutoff@ inside an index result type.
shiftRegisteredResult :: Int -> RegisteredResult -> RegisteredResult
shiftRegisteredResult _ RegLiftedResult = RegLiftedResult
shiftRegisteredResult cutoff (RegIdxResult ty) = RegIdxResult (shiftTy ty)
  where
    shiftTy (R.Bound i)
        | i >= cutoff = R.Bound (i + 1)
        | otherwise = R.Bound i
    shiftTy (R.App f x) = R.App (shiftTy f) (shiftTy x)
    shiftTy (R.Head key args) = R.Head key (map shiftTy args)
    shiftTy (R.Fun flag ma mult dom cod) =
        R.Fun flag (shiftTy ma) (shiftTy mult) (shiftTy dom) (shiftTy cod)
    shiftTy other = other

-- | Add an unused binder under exactly the preceding parameters of each kind.
insertArrowBinder :: Nat -> [Kind] -> [Kind]
insertArrowBinder _ [] = []
insertArrowBinder depth (kind : rest) =
    shiftKind depth kind : insertArrowBinder (Succ depth) rest

-- | Lower a domain in which classifiers are already bound variables.
domainKind :: HeaderPrimitives -> R.RegistryType -> Either String Kind
domainKind p expr = case expr of
    R.Lifted -> pure kType
    R.Constraint -> pure kType
    R.Fun flag matchability multiplicity domain result
        | isTypeRetKind result ->
            KFun
                <$> ordinaryArrow p flag matchability multiplicity
                <*> domainKind p domain
                <*> (shiftKind Zero <$> domainKind p result)
    _ -> kVal <$> domainOperand p expr

-- | Return true when a registry kind arrow ends in @Type@ or @Constraint@.
isTypeRetKind :: R.RegistryType -> Bool
isTypeRetKind R.Lifted = True
isTypeRetKind R.Constraint = True
isTypeRetKind (R.Fun _ _ _ _ res) = isTypeRetKind res
isTypeRetKind _ = False

-- | Only already-bound ordinary operands and value arrows appear in this domain slice.
domainOperand :: HeaderPrimitives -> R.RegistryType -> Either String Ty
domainOperand _ (R.Bound position)
    | position >= 0 = pure (TVar (natural position))
domainOperand p (R.App f x) = TApp <$> domainOperand p f <*> domainOperand p x
domainOperand p (R.Fun flag matchability multiplicity domain result) = do
    m <- ordinaryArrow p flag matchability multiplicity
    tArrLifted ModeP m TMultMany <$> domainOperand p domain <*> domainOperand p result
domainOperand _ _ = Left "unsupported ordinary domain operand"

-- | Convert a validated nonnegative binder position to the kernel index.
natural :: Int -> Nat
natural n
    | n <= 0 = Zero
    | otherwise = Succ (natural (n - 1))

-- | The translation only admits ordinary non-linear arrows between types.
ordinaryArrow :: HeaderPrimitives -> R.Arrow -> R.RegistryType -> R.RegistryType -> Either String Ty
ordinaryArrow p flag matchability multiplicity = do
    unless (flag == R.TypeToType && multiplicity == R.Head (manyKey p) []) (Left "unsupported registry arrow")
    TTm . EMatch <$> matchFlag p matchability

-- | Decode matchability by resolved nominal name.
matchFlag :: HeaderPrimitives -> R.RegistryType -> Either String MatchFlag
matchFlag p m
    | m == R.Head (matchableKey p) [] = pure Matchable
    | m == R.Head (unmatchableKey p) [] = pure Unmatchable
    | otherwise = Left "unrecognized matchability name"

-- | Preserve the binder's programmatic obligation in the admitted header.
programmatic :: R.Quantifier -> Bool
programmatic R.RequiredProgrammatic = True
programmatic R.SpecifiedProgrammatic = True
programmatic R.InferredProgrammatic = True
programmatic _ = False

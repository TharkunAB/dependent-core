{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Admit the header of a portable registry without making its rows executable.
module DHCoreHost.FamilyRegistry.Header (
    HeaderPrimitives (..),
    defaultHeaderPrimitives,
    RegisteredRegistry,
    validateRegisteredRegistry,
    readRegisteredRegistry,
    registeredSource,
    registeredParameters,
    registeredToken,
) where

import Control.Monad (unless)
import DHCore.Dep.Family.RegistryToken (RegistryToken (RegistryToken))
import DHCore.Dep.Syntax (
    Expr (EMatch),
    Kind (KFun, KTy, KType),
    MatchFlag (Matchable, Unmatchable),
    Ty (TApp, TTm, TVar),
    shiftKind,
 )
import qualified DHCoreHost.FamilyRegistry as R
import DHCoreHost.FamilyRegistry.Code (registryCode)
import DHCoreHost.Traverse (kindRefs)
import qualified Data.IntSet as IntSet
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

-- | A complete registry validated for syntax and closed intrinsic header kinds.
data RegisteredRegistry = RegisteredRegistry !R.Registry ![Kind]
    deriving (Eq, Show)

-- | Return the untouched source registry.
registeredSource :: RegisteredRegistry -> R.Registry
registeredSource (RegisteredRegistry source _) = source

-- | Return the parameter telescope obtained from the native header.
registeredParameters :: RegisteredRegistry -> [Kind]
registeredParameters (RegisteredRegistry _ params) = params

{- | Validate the syntax, scope, roles, and closed intrinsic parameter kinds
of a portable registry without minting a 'LinkedRegistryToken'.
-}
validateRegisteredRegistry :: HeaderPrimitives -> R.Registry -> Either String RegisteredRegistry
validateRegisteredRegistry primitives registry = do
    validatePrimitives primitives
    R.validateRegistry registry
    let roles = R.registryRoles registry
    unless (not (null (R.registryRows registry)) && all (== R.Nominal) roles) (Left "expected a registered nominal family")
    params <- parameterKinds primitives (length roles) (R.registryKind registry)
    unless (all (IntSet.null . kindRefs) params) (Left "registered neutral header must not reference signature declarations")
    pure (RegisteredRegistry registry params)

-- | Parse a portable registry string, compare against an external reference, and lower its header.
readRegisteredRegistry :: HeaderPrimitives -> R.Registry -> String -> Either String RegisteredRegistry
readRegisteredRegistry primitives reference encoded = do
    registry <- R.readRegistry reference encoded
    validateRegisteredRegistry primitives registry

-- | Keep the exact name table beside the compact code until the linker verifies it.
registeredToken :: RegisteredRegistry -> Either String ([R.NameKey], RegistryToken)
registeredToken (RegisteredRegistry source params) = do
    (names, code) <- registryCode source
    pure (names, RegistryToken (map natural code) params)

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

-- | Lower a closed Type-result header, with one artificial binder per anonymous arrow.
parameterKinds :: HeaderPrimitives -> Int -> R.RegistryType -> Either String [Kind]
parameterKinds _ 0 R.Lifted = pure []
parameterKinds p arity header
    | arity > 0 = case header of
        R.Forall quant matchability domain result -> do
            unless (programmatic quant) (Left "logical binder in registry header")
            _ <- matchFlag p matchability
            (:) <$> domainKind p domain <*> parameterKinds p (arity - 1) result
        R.Fun flag matchability multiplicity domain result -> do
            _ <- ordinaryArrow p flag matchability multiplicity
            (:) <$> domainKind p domain <*> (insertArrowBinder Zero <$> parameterKinds p (arity - 1) result)
        _ -> Left "unsupported family parameter"
    | otherwise = Left "unexpected family result"

-- | Add an unused binder under exactly the preceding parameters of each kind.
insertArrowBinder :: Nat -> [Kind] -> [Kind]
insertArrowBinder _ [] = []
insertArrowBinder depth (kind : rest) =
    shiftKind depth kind : insertArrowBinder (Succ depth) rest

-- | Lower a domain in which classifiers are already bound variables.
domainKind :: HeaderPrimitives -> R.RegistryType -> Either String Kind
domainKind p expr = case expr of
    R.Lifted -> pure KType
    R.Fun flag matchability multiplicity domain result ->
        KFun
            <$> ordinaryArrow p flag matchability multiplicity
            <*> domainKind p domain
            <*> (shiftKind Zero <$> domainKind p result)
    _ -> KTy <$> domainOperand expr

-- | Only already-bound ordinary operands appear in this domain slice.
domainOperand :: R.RegistryType -> Either String Ty
domainOperand (R.Bound position)
    | position >= 0 = pure (TVar (natural position))
domainOperand (R.App f x) = TApp <$> domainOperand f <*> domainOperand x
domainOperand _ = Left "unsupported ordinary domain operand"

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

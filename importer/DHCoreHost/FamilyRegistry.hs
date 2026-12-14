{-# LANGUAGE DeriveGeneric #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Portable syntax and exact reference checks for a cast-free open family.
module DHCoreHost.FamilyRegistry (
    NameKey (..),
    Namespace (..),
    Role (..),
    Quantifier (..),
    Arrow (..),
    RegistryType (..),
    Capture (..),
    Row (..),
    FamilyMode (..),
    Registry (..),
    NeutralApplication (..),
    validateRegistry,
    validateApplication,
    readRegistry,
    readApplication,
) where

import Control.Monad (unless)
import qualified Data.Binary
import qualified Data.Set as Set
import GHC.Generics (Generic)
import Text.Read (readEither)

-- | A resolved external name in its defining unit and module.
data NameKey = NameKey !Namespace !String !String !String
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary NameKey

-- | Namespaces admitted by the native capture.
data Namespace = TypeName | DataName | ValueName
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Namespace

-- | Role information from the complete native declaration.
data Role = Nominal | Representational | Phantom
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Role

-- | The visibility and termination mode of a quantified binder.
data Quantifier
    = RequiredProgrammatic
    | SpecifiedProgrammatic
    | InferredProgrammatic
    | RequiredLogical
    | SpecifiedLogical
    | InferredLogical
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Quantifier

-- | The native arrow flag. Multiplicity and matchability are separate.
data Arrow
    = TypeToType
    | TypeToConstraint
    | ConstraintToType
    | ConstraintToConstraint
    | LogicalArrow
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Arrow

-- | A registry operand or kind, with de Bruijn binding positions.
data RegistryType
    = Bound !Int
    | Head !NameKey ![RegistryType]
    | App !RegistryType !RegistryType
    | Forall !Quantifier !RegistryType !RegistryType !RegistryType
    | Fun !Arrow !RegistryType !RegistryType !RegistryType !RegistryType
    | Lifted
    | Constraint
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary RegistryType

-- | A row capture with its role and kind in the preceding scope.
data Capture = Capture !Role !RegistryType
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Capture

-- | A full source equation and its own ordered capture telescope.
data Row = Row !NameKey ![Capture] ![RegistryType] !RegistryType
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Row

-- | Only ordinary open family syntax is admitted by this reader.
data FamilyMode = Open
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary FamilyMode

-- | A portable family header and the complete ordered source registry.
data Registry = Registry
    { registryName :: !NameKey
    , registryMode :: !FamilyMode
    , registryKind :: !RegistryType
    , registryRoles :: ![Role]
    , registryRows :: ![Row]
    }
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary Registry

-- | Exact scoped occurrence of a family with an abstract classifier.
data NeutralApplication = NeutralApplication
    { applicationName :: !NameKey
    , applicationScope :: ![RegistryType]
    , applicationClassifier :: !Int
    , applicationOperands :: ![RegistryType]
    , applicationResultKind :: !RegistryType
    }
    deriving (Eq, Read, Show, Generic)

instance Data.Binary.Binary NeutralApplication

-- | Check scope and the structural requirements of the portable registry.
validateRegistry :: Registry -> Either String ()
validateRegistry registry = do
    checkName (registryName registry)
    checkType 0 (registryKind registry)
    unless (headIsType (registryName registry) && endsInLifted arity (registryKind registry)) (Left "family header mismatch")
    unless (length rows == Set.size (Set.fromList [key | Row key _ _ _ <- rows])) (Left "duplicate row axiom")
    mapM_ checkRow rows
  where
    arity = length (registryRoles registry)
    rows = registryRows registry
    checkRow (Row key captures lhs rhs) = do
        checkName key
        unless (length lhs == arity) (Left "row arity mismatch")
        checkTelescope [k | Capture _ k <- captures]
        mapM_ (checkType (length captures)) (rhs : lhs)
    endsInLifted 0 kind = kind == Lifted
    endsInLifted n (Forall _ _ _ rest) = endsInLifted (n - 1) rest
    endsInLifted n (Fun _ _ _ _ rest) = endsInLifted (n - 1) rest
    endsInLifted _ _ = False
    headIsType (NameKey namespace _ _ _) = namespace == TypeName

-- | Check a lexical application against the validated header.
validateApplication :: Registry -> NeutralApplication -> Either String ()
validateApplication registry app = do
    unless (applicationName app == registryName registry) (Left "application family mismatch")
    checkTelescope (applicationScope app)
    let depth = length (applicationScope app)
    checkType depth (Bound (applicationClassifier app))
    mapM_ (checkType depth) (applicationResultKind app : applicationOperands app)
    unless (length (applicationOperands app) + 1 == length (registryRoles registry)) (Left "application arity mismatch")
    unless (applicationResultKind app == Lifted) (Left "application result mismatch")

-- | Parse a portable registry and compare every row with the trusted reference.
readRegistry :: Registry -> String -> Either String Registry
readRegistry reference input = do
    candidate <- readEither input
    validateRegistry candidate
    unless (candidate == reference) (Left "canonical registry mismatch")
    pure candidate

-- | Parse an application and compare it with an independently captured occurrence.
readApplication :: Registry -> NeutralApplication -> String -> Either String NeutralApplication
readApplication registry reference input = do
    candidate <- readEither input
    validateApplication registry candidate
    unless (candidate == reference) (Left "canonical application mismatch")
    pure candidate

-- | Check each binder kind in precisely the scope of its predecessors.
checkTelescope :: [RegistryType] -> Either String ()
checkTelescope = mapM_ (uncurry checkType) . zip [0 ..]

-- | Check all bindings in an operand at the given lexical depth.
checkType :: Int -> RegistryType -> Either String ()
checkType depth ty = case ty of
    Bound i -> unless (i >= 0 && i < depth) (Left "out-of-scope bound variable")
    Head key args -> checkName key >> mapM_ (checkType depth) args
    App fun arg -> mapM_ (checkType depth) [fun, arg]
    Forall _ matchability kind body -> do
        mapM_ (checkType depth) [matchability, kind]
        checkType (depth + 1) body
    Fun _ matchability multiplicity domain result ->
        mapM_ (checkType depth) [matchability, multiplicity, domain, result]
    Lifted -> pure ()
    Constraint -> pure ()

-- | Reject an unresolved external name.
checkName :: NameKey -> Either String ()
checkName (NameKey _ unit definingModule occurrence) =
    unless (all (not . null) [unit, definingModule, occurrence]) (Left "unresolved external name")

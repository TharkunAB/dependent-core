{-# LANGUAGE DeriveGeneric #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Portable syntax and exact reference checks for an open family.
module DHCoreHost.FamilyRegistry (
    NameKey (..),
    Namespace (..),
    Role (..),
    Quantifier (..),
    Arrow (..),
    TermHead (..),
    CoSelector (..),
    CoSide (..),
    CoAxiomRef (..),
    RegistryCo (..),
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

-- | A function head in a retained term-application index or coercion.
data TermHead
    = TermLocal !Int
    | TermGlobal !NameKey
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary TermHead

-- | A portable coercion selector mirroring GHC's @CoSel@.
data CoSelector
    = SelectTyCon !Int !Role
    | SelectFunMatch
    | SelectFunMult
    | SelectFunArg
    | SelectFunRes
    | SelectForAllMatch
    | SelectForAllKind
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary CoSelector

-- | Direction of a left or right application coercion projection.
data CoSide = SideLeft | SideRight
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary CoSide

-- | A resolved axiom reference inside a portable coercion.
data CoAxiomRef
    = AxiomUnbranched !NameKey
    | AxiomBranched !NameKey !Int
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary CoAxiomRef

-- | A portable coercion captured verbatim inside a registry row.
data RegistryCo
    = CoRefl !RegistryType
    | CoGRefl !Role !RegistryType !(Maybe RegistryCo)
    | CoTyConApp !Role !NameKey ![RegistryCo]
    | CoApp !RegistryCo !RegistryCo
    | CoFun !Role !Arrow !Arrow !RegistryCo !RegistryCo !RegistryCo !RegistryCo
    | CoForAll !Quantifier !Quantifier !RegistryType !RegistryCo !(Maybe RegistryCo) !RegistryCo
    | CoDepFun !Quantifier !Quantifier !RegistryType !(Maybe RegistryCo) !RegistryCo
    | CoAxiom !CoAxiomRef ![RegistryCo]
    | CoSym !RegistryCo
    | CoTrans !RegistryCo !RegistryCo
    | CoSel !CoSelector !RegistryCo
    | CoLR !CoSide !RegistryCo
    | CoInst !RegistryCo !RegistryCo
    | CoKind !RegistryCo
    | CoSub !RegistryCo
    | CoVar !Int
    | CoTermApp !TermHead !RegistryCo
    deriving (Eq, Ord, Read, Show, Generic)

instance Data.Binary.Binary RegistryCo

-- | A registry operand or kind, with de Bruijn binding positions.
data RegistryType
    = Bound !Int
    | Head !NameKey ![RegistryType]
    | App !RegistryType !RegistryType
    | Forall !Quantifier !RegistryType !RegistryType !RegistryType
    | Fun !Arrow !RegistryType !RegistryType !RegistryType !RegistryType
    | Lifted
    | Constraint
    | Cast !RegistryType !RegistryCo
    | CoercionArg !RegistryCo
    | TermVar !Int
    | TermApp !TermHead !RegistryType
    | DepFun !Quantifier !RegistryType !RegistryType
    | Exists !Bool !RegistryType !RegistryType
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
    unless (headIsType (registryName registry) && validHeaderResult arity (registryKind registry)) (Left "family header mismatch")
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
    validHeaderResult 0 Lifted = True
    validHeaderResult 0 Constraint = True
    validHeaderResult 0 kind = isIndexResult kind
    validHeaderResult n (Forall _ _ _ rest) | n > 0 = validHeaderResult (n - 1) rest
    validHeaderResult n (Fun _ _ _ _ rest) | n > 0 = validHeaderResult (n - 1) rest
    validHeaderResult _ _ = False
    headIsType (NameKey namespace _ _ _) = namespace == TypeName

-- | Return true when an arity-zero result syntax describes a value index kind.
isIndexResult :: RegistryType -> Bool
isIndexResult (Bound _) = True
isIndexResult (App fun arg) = isIndexResult fun && isIndexResult arg
isIndexResult (Head (NameKey TypeName _ _ _) args) = all isIndexResult args
isIndexResult (Fun _ _ _ dom res) = isIndexResult dom && isIndexResult res
isIndexResult _ = False

-- | Check a lexical application against the validated header.
validateApplication :: Registry -> NeutralApplication -> Either String ()
validateApplication registry app = do
    unless (applicationName app == registryName registry) (Left "application family mismatch")
    checkTelescope (applicationScope app)
    let depth = length (applicationScope app)
    checkType depth (Bound (applicationClassifier app))
    mapM_ (checkType depth) (applicationResultKind app : applicationOperands app)
    unless (length (applicationOperands app) + 1 == length (registryRoles registry)) (Left "application arity mismatch")
    unless
        ( applicationResultKind app == Lifted
            || applicationResultKind app == Constraint
            || isIndexResult (applicationResultKind app)
        )
        (Left "application result mismatch")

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
    Cast body co -> checkType depth body >> checkCo depth co
    CoercionArg co -> checkCo depth co
    TermVar i -> unless (i >= 0 && i < depth) (Left "out-of-scope term variable")
    TermApp headRef arg -> checkTermHead depth headRef >> checkType depth arg
    DepFun _ dom res -> checkType depth dom >> checkType (depth + 1) res
    Exists _ kind body -> checkType depth kind >> checkType (depth + 1) body

-- | Check all bindings and names in a portable coercion at the given lexical depth.
checkCo :: Int -> RegistryCo -> Either String ()
checkCo depth co = case co of
    CoRefl ty -> checkType depth ty
    CoGRefl _ ty mCo -> checkType depth ty >> mapM_ (checkCo depth) mCo
    CoTyConApp _ key args -> checkName key >> mapM_ (checkCo depth) args
    CoApp f x -> checkCo depth f >> checkCo depth x
    CoFun _ _ _ ma mult arg res -> mapM_ (checkCo depth) [ma, mult, arg, res]
    CoForAll _ _ kind ma mKindCo body -> do
        checkType depth kind
        checkCo depth ma
        mapM_ (checkCo depth) mKindCo
        checkCo (depth + 1) body
    CoDepFun _ _ domTy mDomCo body -> do
        checkType depth domTy
        mapM_ (checkCo depth) mDomCo
        checkCo (depth + 1) body
    CoAxiom ax args -> checkAxiomRef ax >> mapM_ (checkCo depth) args
    CoSym inner -> checkCo depth inner
    CoTrans l r -> checkCo depth l >> checkCo depth r
    CoSel sel inner -> checkCoSelector sel >> checkCo depth inner
    CoLR _ inner -> checkCo depth inner
    CoInst inner arg -> checkCo depth inner >> checkCo depth arg
    CoKind inner -> checkCo depth inner
    CoSub inner -> checkCo depth inner
    CoVar i -> unless (i >= 0 && i < depth) (Left "out-of-scope coercion variable")
    CoTermApp headRef arg -> checkTermHead depth headRef >> checkCo depth arg

-- | Check a local or global term-application head at the given lexical depth.
checkTermHead :: Int -> TermHead -> Either String ()
checkTermHead depth (TermLocal i) = unless (i >= 0 && i < depth) (Left "out-of-scope term head variable")
checkTermHead _ (TermGlobal key) = checkName key

-- | Check an axiom reference inside a portable coercion.
checkAxiomRef :: CoAxiomRef -> Either String ()
checkAxiomRef (AxiomUnbranched key) = checkName key
checkAxiomRef (AxiomBranched key idx) = do
    checkName key
    unless (idx >= 0) (Left "negative coercion axiom branch index")

-- | Check a coercion selector index.
checkCoSelector :: CoSelector -> Either String ()
checkCoSelector (SelectTyCon idx _) = unless (idx >= 0) (Left "negative coercion selector index")
checkCoSelector _ = pure ()

-- | Reject an unresolved external name.
checkName :: NameKey -> Either String ()
checkName (NameKey _ unit definingModule occurrence) =
    unless (all (not . null) [unit, definingModule, occurrence]) (Left "unresolved external name")

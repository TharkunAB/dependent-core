{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Intern the names in a complete portable registry for canonical comparison.
module DHCoreHost.FamilyRegistry.Code (registryCode) where

import qualified DHCoreHost.FamilyRegistry as R
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

data Field = Number !Int | Key !R.NameKey

{- | Return the exact name table and the tagged registry spine. Each
variable-length group has its length before its contents. Compare the
name table before comparing spines across captures.
-}
registryCode :: R.Registry -> Either String ([R.NameKey], [Int])
registryCode registry = do
    let fields = encodeRegistry registry
        names = Set.toAscList (Set.fromList [key | Key key <- fields])
        indices = Map.fromList (zip names [0 ..])
        resolve (Number n) = pure n
        resolve (Key key) = maybe (Left "name not in registry code table") Right (Map.lookup key indices)
    code <- traverse resolve fields
    pure (names, code)

encodeRegistry :: R.Registry -> [Field]
encodeRegistry (R.Registry name R.Open kind roles rows) =
    [Number 1, Key name, Number 0]
        ++ encodeType kind
        ++ vector (pure . encodeRole) roles
        ++ vector encodeRow rows

encodeRow :: R.Row -> [Field]
encodeRow (R.Row name captures lhs rhs) =
    Key name : vector encodeCapture captures ++ vector encodeType lhs ++ encodeType rhs

encodeCapture :: R.Capture -> [Field]
encodeCapture (R.Capture role kind) = encodeRole role : encodeType kind

encodeRole :: R.Role -> Field
encodeRole R.Nominal = Number 0
encodeRole R.Representational = Number 1
encodeRole R.Phantom = Number 2

encodeType :: R.RegistryType -> [Field]
encodeType ty = case ty of
    R.Bound i -> [Number 0, Number i]
    R.Head name args -> Number 1 : Key name : vector encodeType args
    R.App fun arg -> Number 2 : encodeType fun ++ encodeType arg
    R.Forall quant matchability kind body -> Number 3 : encodeQuantifier quant : concatMap encodeType [matchability, kind, body]
    R.Fun flag matchability multiplicity domain result -> Number 4 : encodeArrow flag : concatMap encodeType [matchability, multiplicity, domain, result]
    R.Lifted -> [Number 5]
    R.Constraint -> [Number 6]

encodeQuantifier :: R.Quantifier -> Field
encodeQuantifier R.RequiredProgrammatic = Number 0
encodeQuantifier R.SpecifiedProgrammatic = Number 1
encodeQuantifier R.InferredProgrammatic = Number 2
encodeQuantifier R.RequiredLogical = Number 3
encodeQuantifier R.SpecifiedLogical = Number 4
encodeQuantifier R.InferredLogical = Number 5

encodeArrow :: R.Arrow -> Field
encodeArrow R.TypeToType = Number 0
encodeArrow R.TypeToConstraint = Number 1
encodeArrow R.ConstraintToType = Number 2
encodeArrow R.ConstraintToConstraint = Number 3
encodeArrow R.LogicalArrow = Number 4

vector :: (a -> [Field]) -> [a] -> [Field]
vector encode values = Number (length values) : concatMap encode values

{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Structural identity and header of a registered family.
module DHCore.Dep.Family.RegistryToken (
    RegistryToken (..),
    LinkedRegistryToken,
    linkRegistryToken,
    linkedParameters (..),
    tokenParameters (..),
    sameRegistryToken,
    sameRegistryParameters,
) where

import DHCore.Dep.Eq (eqKind)
import DHCore.Dep.Syntax (Kind)
import Data.Nat.Dependent (Nat)
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.List (List)

{- Note [Registered family identity]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The code holds the complete source registry with names replaced by
positions in the reader's checked name table. The reader compares the
name table and whole registry before it compares these tokens. A token
from another name table has no identity there. It grants no executable
equation.
-}

-- | Scoped structural code and the parameter kinds it requires.
data RegistryToken = RegistryToken (List Nat) (List Kind)
    deriving (Eq, Show)

-- | A nonempty registry compared with an explicit reference.
data LinkedRegistryToken = LinkedRegistryToken RegistryToken
    deriving (Eq, Show)

-- | Admit an exact token within the reader's verified name table.
linkRegistryToken :: foreach (expected :: RegistryToken) (actual :: RegistryToken) -> Maybe LinkedRegistryToken
linkRegistryToken (RegistryToken [] _) _ = Nothing
linkRegistryToken expected actual = case sameRegistryToken expected actual of
    Just Refl -> Just (LinkedRegistryToken actual)
    Nothing -> Nothing

-- | Return the header of the linked token.
linkedParameters :: LinkedRegistryToken -> List Kind
linkedParameters (LinkedRegistryToken token) = tokenParameters token

-- | Return the ordinary kind at each declared parameter position.
tokenParameters :: RegistryToken -> List Kind
tokenParameters (RegistryToken _ ks) = ks

-- | Establish equality with an explicitly supplied token in the same name table.
sameRegistryToken :: foreach (expected :: RegistryToken) (actual :: RegistryToken) -> Maybe (expected :~: actual)
sameRegistryToken (RegistryToken source ks) (RegistryToken supplied ls) =
    case sameCode source supplied of
        Just Refl -> case sameRegistryParameters ks ls of
            Just Refl -> Just Refl
            Nothing -> Nothing
        Nothing -> Nothing

-- | Establish equality of the complete dependent header in lexical order.
sameRegistryParameters :: foreach (expected :: List Kind) (actual :: List Kind) -> Maybe (expected :~: actual)
sameRegistryParameters [] [] = Just Refl
sameRegistryParameters (k : ks) (l : ls) = case eqKind k l of
    Just Refl -> case sameRegistryParameters ks ls of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
sameRegistryParameters _ _ = Nothing

-- | Compare structural codes without trusting a hash or presentation equality.
sameCode :: foreach (expected :: List Nat) (actual :: List Nat) -> Maybe (expected :~: actual)
sameCode [] [] = Just Refl
sameCode (n : ns) (m : ms) = case eqNatMaybe n m of
    Just Refl -> case sameCode ns ms of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
sameCode _ _ = Nothing

{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Authenticate a complete portable registry against an external reference.
module DHCoreHost.FamilyRegistry.Link (
    RegistryClaim (..),
    linkRegisteredRegistry,
    linkRegisteredDeclaration,
) where

import Control.Monad (unless)
import DHCore.Dep.Family.Pattern (FamilyMode (RegisteredNeutral))
import DHCore.Dep.Family.RegistryToken (linkRegistryToken)
import DHCore.Dep.Sig (Decl (MkFamilyDecl))
import qualified DHCoreHost.FamilyRegistry as R
import DHCoreHost.FamilyRegistry.Header (
    HeaderPrimitives,
    readRegisteredRegistry,
    registeredParameters,
    registeredToken,
    validateRegisteredRegistry,
 )
import DHCoreHost.Traverse (kindRefs)
import qualified Data.IntSet as IntSet

-- | The artifact position and canonical source identity claimed by a sidecar.
data RegistryClaim = RegistryClaim
    { claimSlot :: !Int
    , claimFamily :: !R.NameKey
    , claimRegistry :: !String
    }
    deriving (Eq, Read, Show)

{- | Authenticate a decoded portable registry against an independently supplied
canonical reference and mint a 'RegisteredNeutral' declaration.

Both registries must pass full syntax, scope, role, and closed-intrinsic-header
checks, match verbatim on every row and on the complete name table, and agree
on the compact 'RegistryToken'.
-}
linkRegisteredRegistry ::
    HeaderPrimitives ->
    R.Registry ->
    R.Registry ->
    Either String Decl
linkRegisteredRegistry primitives reference supplied = do
    expected <- validateRegisteredRegistry primitives reference
    candidate <- validateRegisteredRegistry primitives supplied
    unless (supplied == reference) (Left "canonical registry mismatch")
    (expectedNames, expectedToken) <- registeredToken expected
    (suppliedNames, suppliedToken) <- registeredToken candidate
    unless (suppliedNames == expectedNames) (Left "registered name table mismatch")
    let params = registeredParameters candidate
    unless (all (IntSet.null . kindRefs) params) (Left "registered neutral header must not reference signature declarations")
    case linkRegistryToken expectedToken suppliedToken of
        Just token -> pure (MkFamilyDecl params (RegisteredNeutral token) [])
        Nothing -> Left "registered token mismatch"

{- | Check a serialized registry claim against independent source and slot references.
The compact token has meaning only after matching the complete source
registry and its exact name table.
-}
linkRegisteredDeclaration ::
    HeaderPrimitives ->
    R.Registry ->
    [(Int, R.NameKey)] ->
    RegistryClaim ->
    Either String Decl
linkRegisteredDeclaration primitives reference actualSlots claim = do
    let expectedName = R.registryName reference
        slot = claimSlot claim
    unless (slot >= 0 && claimFamily claim == expectedName) (Left "wrong registered family identity")
    unless
        ( [key | (i, key) <- actualSlots, i == slot] == [expectedName]
            && [i | (i, key) <- actualSlots, key == expectedName] == [slot]
        )
        (Left "wrong registered declaration slot")
    expected <- readRegisteredRegistry primitives reference (show reference)
    supplied <- readRegisteredRegistry primitives reference (claimRegistry claim)
    (expectedNames, expectedToken) <- registeredToken expected
    (suppliedNames, suppliedToken) <- registeredToken supplied
    unless (suppliedNames == expectedNames) (Left "registered name table mismatch")
    case linkRegistryToken expectedToken suppliedToken of
        Just token -> pure (MkFamilyDecl (registeredParameters supplied) (RegisteredNeutral token) [])
        Nothing -> Left "registered token mismatch"

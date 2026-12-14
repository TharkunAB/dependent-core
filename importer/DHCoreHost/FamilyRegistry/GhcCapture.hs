{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Capture live GHC open type-family registries into portable GHC-free syntax.

This module links @-package ghc@ and must only be imported by GHC-linked
importer/exporter drivers, never by "DHCoreHost.OHS", "DHCoreHost.Link",
or @dhcore-check@.
-}
module DHCoreHost.FamilyRegistry.GhcCapture (
    portableRegistry,
    portableName,
) where

import Control.Monad (unless)
import qualified DHCore.DepImport.Family as Fam
import qualified DHCoreHost.FamilyRegistry as R
import Data.List (elemIndex)
import GHC.Builtin.WiredIn.Types (
    boxedRepDataConTyCon,
    cONSTRAINTTyCon,
    constraintKindTyCon,
    liftedDataConTyCon,
    liftedRepTyCon,
    liftedTypeKindTyCon,
    tYPETyCon,
 )
import GHC.Core.Coercion.Axiom
import GHC.Core.TyCo.Rep (Type (..))
import GHC.Core.TyCon (tyConKind, tyConName, tyConRoles)
import GHC.Types.Name (
    Name,
    isDataConNameSpace,
    isTcClsNameSpace,
    nameModule_maybe,
    nameOccName,
    occNameSpace,
    occNameString,
    varName,
 )
import GHC.Types.Var (
    ForAllTyFlag (InvisibleForAll, RequiredForAll),
    FunTyFlag (..),
    Specificity (..),
    TerminationMode (..),
    Var,
    VarBndr (Bndr),
    isTyVar,
    tyVarKind,
 )
import GHC.Unit.Module (moduleName, moduleNameString, moduleUnit)
import GHC.Unit.Types (unitString)
import GHC.Utils.Outputable (ppr, showSDocUnsafe)

-- | Capture the exact native open family declaration and every captured row.
portableRegistry :: Fam.FamilyDecl -> Either String R.Registry
portableRegistry decl = do
    unless (Fam.familyFlavour decl == Fam.OpenFamily) (Left "only ordinary open family syntax is supported")
    let tc = Fam.familyTyCon decl
    registry <-
        R.Registry
            <$> portableName (tyConName tc)
            <*> pure R.Open
            <*> portableType [] (tyConKind tc)
            <*> pure (map portableRole (tyConRoles tc))
            <*> traverse portableRow (Fam.familyBranches decl)
    R.validateRegistry registry
    pure registry

portableRow :: (Name, CoAxBranch) -> Either String R.Row
portableRow (name, branch) = do
    let captures = coAxBranchTyVars branch
        roles = coAxBranchRoles branch
        scope = reverse captures
    unless (null (coAxBranchCoVars branch) && null (cab_eta_tvs branch) && null (coAxBranchIncomps branch)) $
        Left "coercion or eta capture, or incompatible branch metadata"
    unless (all isTyVar captures && length captures == length roles) (Left "unsupported capture telescope")
    kinds <- portableTelescope captures
    R.Row
        <$> portableName name
        <*> pure (zipWith R.Capture (map portableRole roles) kinds)
        <*> traverse (portableType scope) (coAxBranchLHS branch)
        <*> portableType scope (coAxBranchRHS branch)

portableTelescope :: [Var] -> Either String [R.RegistryType]
portableTelescope = go []
  where
    go _ [] = pure []
    go scope (tv : rest) =
        (:) <$> portableType scope (tyVarKind tv) <*> go (tv : scope) rest

portableType :: [Var] -> Type -> Either String R.RegistryType
portableType scope ty = case ty of
    TyVarTy v -> R.Bound <$> position scope v
    TyConApp tc args
        | tc == liftedTypeKindTyCon && null args -> pure R.Lifted
        | tc == constraintKindTyCon && null args -> pure R.Constraint
        | [rep] <- args, isLiteralLiftedRep rep, tc == tYPETyCon -> pure R.Lifted
        | [rep] <- args, isLiteralLiftedRep rep, tc == cONSTRAINTTyCon -> pure R.Constraint
        | otherwise -> R.Head <$> portableName (tyConName tc) <*> traverse (portableType scope) args
    AppTy fun arg -> R.App <$> portableType scope fun <*> portableType scope arg
    ForAllTy matchability (Bndr v flag) body
        | isTyVar v ->
            R.Forall (portableQuantifier flag)
                <$> portableType scope matchability
                <*> portableType scope (tyVarKind v)
                <*> portableType (v : scope) body
    FunTy flag matchability multiplicity domain result ->
        R.Fun (portableArrow flag)
            <$> portableType scope matchability
            <*> portableType scope multiplicity
            <*> portableType scope domain
            <*> portableType scope result
    _ -> Left ("unsupported registry syntax " ++ showSDocUnsafe (ppr ty))

isLiteralLiftedRep :: Type -> Bool
isLiteralLiftedRep ty = case ty of
    TyConApp tc [] -> tc == liftedRepTyCon
    TyConApp tc [TyConApp l []] -> tc == boxedRepDataConTyCon && l == liftedDataConTyCon
    _ -> False

position :: [Var] -> Var -> Either String Int
position scope v = maybe (Left "unbound native capture") Right (elemIndex v scope)

-- | Convert a resolved external GHC 'Name' to a portable 'R.NameKey'.
portableName :: Name -> Either String R.NameKey
portableName name = do
    origin <- maybe (Left "nonexternal name in registry") Right (nameModule_maybe name)
    let occ = nameOccName name
        namespace = occNameSpace occ
    tag <-
        if isTcClsNameSpace namespace
            then pure R.TypeName
            else
                if isDataConNameSpace namespace
                    then pure R.DataName
                    else
                        if namespace == varName
                            then pure R.ValueName
                            else Left "unsupported name namespace"
    pure (R.NameKey tag (unitString (moduleUnit origin)) (moduleNameString (moduleName origin)) (occNameString occ))

portableRole :: Role -> R.Role
portableRole Nominal = R.Nominal
portableRole Representational = R.Representational
portableRole Phantom = R.Phantom

portableQuantifier :: ForAllTyFlag -> R.Quantifier
portableQuantifier (RequiredForAll ProgrammaticMode) = R.RequiredProgrammatic
portableQuantifier (InvisibleForAll ProgrammaticMode SpecifiedSpec) = R.SpecifiedProgrammatic
portableQuantifier (InvisibleForAll ProgrammaticMode InferredSpec) = R.InferredProgrammatic
portableQuantifier (RequiredForAll LogicalMode) = R.RequiredLogical
portableQuantifier (InvisibleForAll LogicalMode SpecifiedSpec) = R.SpecifiedLogical
portableQuantifier (InvisibleForAll LogicalMode InferredSpec) = R.InferredLogical

portableArrow :: FunTyFlag -> R.Arrow
portableArrow FTF_T_T = R.TypeToType
portableArrow FTF_T_C = R.TypeToConstraint
portableArrow FTF_C_T = R.ConstraintToType
portableArrow FTF_C_C = R.ConstraintToConstraint
portableArrow FTF_Logical = R.LogicalArrow

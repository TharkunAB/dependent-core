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
import GHC.Core.TyCo.Rep (CoSel (..), Coercion (..), ForAllSel (..), FunSel (..), MCoercion (..), Type (..))
import GHC.Core.TyCon (tyConKind, tyConName, tyConRoles)
import GHC.Types.Basic (LeftOrRight (..))
import GHC.Types.Id (idName, idType)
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
    DepFunTyFlag (InvisibleDepFun, VisibleDepFun),
    ExistsTyFlag (..),
    ForAllTyFlag (InvisibleForAll, RequiredForAll),
    FunTyFlag (..),
    Specificity (..),
    TerminationMode (..),
    Var,
    VarBndr (Bndr),
    isCoVar,
    isTyVar,
    tyVarKind,
    varType,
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
    TermVarTy v -> R.TermVar <$> position scope v
    TermAppTy f arg -> R.TermApp <$> portableTermHead scope f <*> portableType scope arg
    DepFunTy flag b res ->
        R.DepFun (portableDepFunFlag flag)
            <$> portableType scope (idType b)
            <*> portableType (b : scope) res
    ExistsTy flag tv body ->
        R.Exists (flag == ExplicitExists)
            <$> portableType scope (tyVarKind tv)
            <*> portableType (tv : scope) body
    TyConApp tc args
        | tc == liftedTypeKindTyCon && null args -> pure R.Lifted
        | tc == constraintKindTyCon && null args -> pure R.Constraint
        | [rep] <- args, isLiteralLiftedRep rep, tc == tYPETyCon -> pure R.Lifted
        | [rep] <- args, isLiteralLiftedRep rep, tc == cONSTRAINTTyCon -> pure R.Constraint
        | otherwise -> R.Head <$> portableName (tyConName tc) <*> traverse (portableType scope) args
    AppTy fun arg -> R.App <$> portableType scope fun <*> portableType scope arg
    ForAllTy matchability (Bndr v flag) body
        | isTyVar v || isCoVar v ->
            R.Forall (portableQuantifier flag)
                <$> portableType scope matchability
                <*> portableType scope (varType v)
                <*> portableType (v : scope) body
    FunTy flag matchability multiplicity domain result ->
        R.Fun (portableArrow flag)
            <$> portableType scope matchability
            <*> portableType scope multiplicity
            <*> portableType scope domain
            <*> portableType scope result
    CastTy body co -> R.Cast <$> portableType scope body <*> portableCo scope co
    CoercionTy co -> R.CoercionArg <$> portableCo scope co
    _ -> Left ("unsupported registry syntax " ++ showSDocUnsafe (ppr ty))

portableTermHead :: [Var] -> Var -> Either String R.TermHead
portableTermHead scope f = case elemIndex f scope of
    Just idx -> pure (R.TermLocal idx)
    Nothing -> R.TermGlobal <$> portableName (idName f)

portableCo :: [Var] -> Coercion -> Either String R.RegistryCo
portableCo scope co = case co of
    Refl ty -> R.CoRefl <$> portableType scope ty
    GRefl role ty mCo ->
        R.CoGRefl (portableRole role) <$> portableType scope ty <*> portableMCo scope mCo
    TyConAppCo role tc args ->
        R.CoTyConApp (portableRole role) <$> portableName (tyConName tc) <*> traverse (portableCo scope) args
    AppCo f x -> R.CoApp <$> portableCo scope f <*> portableCo scope x
    FunCo role afl afr ma mult arg res ->
        R.CoFun (portableRole role) (portableArrow afl) (portableArrow afr)
            <$> portableCo scope ma
            <*> portableCo scope mult
            <*> portableCo scope arg
            <*> portableCo scope res
    ForAllCo tcv visL visR ma mKindCo body
        | isTyVar tcv || isCoVar tcv ->
            R.CoForAll (portableQuantifier visL) (portableQuantifier visR)
                <$> portableType scope (varType tcv)
                <*> portableCo scope ma
                <*> portableMCo scope mKindCo
                <*> portableCo (tcv : scope) body
    DepFunCo visL visR b mDomCo body ->
        R.CoDepFun (portableDepFunFlag visL) (portableDepFunFlag visR)
            <$> portableType scope (idType b)
            <*> portableMCo scope mDomCo
            <*> portableCo (b : scope) body
    AxiomCo rule args ->
        R.CoAxiom <$> portableAxiomRule rule <*> traverse (portableCo scope) args
    SymCo inner -> R.CoSym <$> portableCo scope inner
    TransCo l r -> R.CoTrans <$> portableCo scope l <*> portableCo scope r
    SelCo sel inner -> R.CoSel (portableCoSel sel) <$> portableCo scope inner
    LRCo side inner -> R.CoLR (portableLeftOrRight side) <$> portableCo scope inner
    InstCo inner arg -> R.CoInst <$> portableCo scope inner <*> portableCo scope arg
    KindCo inner -> R.CoKind <$> portableCo scope inner
    SubCo inner -> R.CoSub <$> portableCo scope inner
    CoVarCo cv -> R.CoVar <$> position scope cv
    TermAppCo f arg -> R.CoTermApp <$> portableTermHead scope f <*> portableCo scope arg
    UnivCo{} -> Left ("unsupported registry coercion " ++ showSDocUnsafe (ppr co))
    HoleCo{} -> Left ("unsupported registry coercion " ++ showSDocUnsafe (ppr co))
    _ -> Left ("unsupported registry coercion " ++ showSDocUnsafe (ppr co))

portableMCo :: [Var] -> MCoercion -> Either String (Maybe R.RegistryCo)
portableMCo _ MRefl = pure Nothing
portableMCo scope (MCo co) = Just <$> portableCo scope co

portableAxiomRule :: CoAxiomRule -> Either String R.CoAxiomRef
portableAxiomRule (UnbranchedAxiom ax) = R.AxiomUnbranched <$> portableName (coAxiomName ax)
portableAxiomRule (BranchedAxiom ax idx) = R.AxiomBranched <$> portableName (coAxiomName ax) <*> pure idx
portableAxiomRule rule = Left ("unsupported registry axiom rule " ++ showSDocUnsafe (ppr rule))

portableCoSel :: CoSel -> R.CoSelector
portableCoSel (SelTyCon idx role) = R.SelectTyCon idx (portableRole role)
portableCoSel (SelFun SelMatch) = R.SelectFunMatch
portableCoSel (SelFun SelMult) = R.SelectFunMult
portableCoSel (SelFun SelArg) = R.SelectFunArg
portableCoSel (SelFun SelRes) = R.SelectFunRes
portableCoSel (SelForAll SelFAMatch) = R.SelectForAllMatch
portableCoSel (SelForAll SelKind) = R.SelectForAllKind

portableLeftOrRight :: LeftOrRight -> R.CoSide
portableLeftOrRight CLeft = R.SideLeft
portableLeftOrRight CRight = R.SideRight

portableDepFunFlag :: DepFunTyFlag -> R.Quantifier
portableDepFunFlag (VisibleDepFun ProgrammaticMode) = R.RequiredProgrammatic
portableDepFunFlag (InvisibleDepFun ProgrammaticMode SpecifiedSpec) = R.SpecifiedProgrammatic
portableDepFunFlag (InvisibleDepFun ProgrammaticMode InferredSpec) = R.InferredProgrammatic
portableDepFunFlag (VisibleDepFun LogicalMode) = R.RequiredLogical
portableDepFunFlag (InvisibleDepFun LogicalMode SpecifiedSpec) = R.SpecifiedLogical
portableDepFunFlag (InvisibleDepFun LogicalMode InferredSpec) = R.InferredLogical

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

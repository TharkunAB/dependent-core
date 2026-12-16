{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Compile recursive constructor fields into indexed codes and predicate trees.
module DHCore.Dep.Sized.NbE.ConstructorCode (
    Bin (..),
    BinPath (..),
    LookupPath (..),
    MuCode (..),
    MuDeclCodes,
    MuDeclTree,
    NuCode (..),
    NuDeclCodes,
    NuDeclTree,
    evalFieldSize1 (..),
    lookupDeclCons (..),
    lookupDeclConsEq,
    lookupPathUnique,
    mentionsDecl (..),
    muConsCodes (..),
    muConsTree (..),
    muFieldCode (..),
    muFieldCodeIf (..),
    muFieldTree (..),
    muFieldTreeIf (..),
    muFieldsCodes (..),
    muFieldsTree (..),
    nuConsCodes (..),
    nuConsTree (..),
    nuFieldCode (..),
    nuFieldTree (..),
    nuFieldsCodes (..),
    nuFieldsTree (..),
    orBool (..),
    posNoSelf,
) where

import DHCore.Dep.Sig (Lookup (..))
import DHCore.Dep.Sized.Algebra (ExtSizeExpr (..), NatInf (..), SizeExpr (..))
import DHCore.Dep.Sized.Variance (
    PosSTy (..),
    PosSTys (..),
    SConSpec (..),
    SDecl (..),
    SSig,
    STy (..),
    instSTyParams (..),
    shiftSTysSize (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), eqNat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Binary tree holding compiled base field types or semantic predicates.
data Bin a
    = BEmpty
    | BLeaf a
    | BNode (Bin a) (Bin a)
    deriving (Eq, Show)

-- | First-order path addressing a subtree inside a uniform 'Bin' predicate tree.
data BinPath
    = BPHere
    | BPL BinPath
    | BPR BinPath
    deriving (Eq, Show)

-- | First-order constructor lookup recording the exact 'BinPath' into a uniform predicate tree.
type LookupPath :: forall a. List a -> Nat -> BinPath -> BinPath -> a -> Type
data LookupPath xs c base p x where
    LPHere :: LookupPath (x : xs) Zero base (BPL base) x
    LPThere :: LookupPath xs c (BPR base) p x -> LookupPath (y : xs) (Succ c) base p x

-- | Uniqueness of 'LookupPath' at the same constructor index.
lookupPathUnique ::
    LookupPath xs c base p1 x1 ->
    LookupPath xs c base p2 x2 ->
    Tuple2 (p1 :~: p2) (x1 :~: x2)
lookupPathUnique LPHere LPHere = (Refl, Refl)
lookupPathUnique (LPThere l1) (LPThere l2) = lookupPathUnique l1 l2

-- | Boolean disjunction helper with direct equations for type-level reduction.
orBool :: Bool -> Bool -> Bool
orBool True _ = True
orBool False b = b

-- | Test whether declaration index @d@ occurs inside an 'STy'.
mentionsDecl :: Nat -> STy -> Bool
mentionsDecl _ (STVar _) = False
mentionsDecl _ STUnit = False
mentionsDecl _ STBool = False
mentionsDecl _ STNat = False
mentionsDecl d (STProd a b) = orBool (mentionsDecl d a) (mentionsDecl d b)
mentionsDecl d (STArr a b) = orBool (mentionsDecl d a) (mentionsDecl d b)
mentionsDecl d (STAllSize b) = mentionsDecl d b
mentionsDecl d (STLtArr _ _ b) = mentionsDecl d b
mentionsDecl d (STLeArr _ _ b) = mentionsDecl d b
mentionsDecl d (STDelayed _ b) = mentionsDecl d b
mentionsDecl d (STList _ a) = mentionsDecl d a
mentionsDecl d (STMu d' _ as) = orBool (eqNat d d') (mentionsDeclList d as)
mentionsDecl d (STNu d' _ as) = orBool (eqNat d d') (mentionsDeclList d as)
mentionsDecl d (STAllType b) = mentionsDecl d b

-- | Test whether declaration index @d@ occurs inside a list of 'STy'.
mentionsDeclList :: Nat -> List STy -> Bool
mentionsDeclList _ [] = False
mentionsDeclList d (t : ts) = orBool (mentionsDecl d t) (mentionsDeclList d ts)

-- | Helper evaluating a size variable of depth 1 at @m :: Nat@.
evalFieldSize1Var :: Nat -> Nat -> NatInf
evalFieldSize1Var m Zero = FinNat m
evalFieldSize1Var _ (Succ _) = FinNat Zero

-- | Helper evaluating a finite field size of depth 1 at @m :: Nat@.
evalFieldSize1Fin :: Nat -> SizeExpr -> NatInf
evalFieldSize1Fin _ Size0 = FinNat Zero
evalFieldSize1Fin m (SVar v) = evalFieldSize1Var m v
evalFieldSize1Fin _ (SizeUp _) = FinNat Zero
evalFieldSize1Fin _ (SizeMax _ _) = FinNat Zero

-- | Evaluate a field size of depth 1 (@Size0@, @Infty@, or @SVar Zero@) at @m :: Nat@.
evalFieldSize1 :: Nat -> ExtSizeExpr -> NatInf
evalFieldSize1 _ EInfty = Infty
evalFieldSize1 m (EFin s) = evalFieldSize1Fin m s

-- | Compiled syntactic code for an inductive constructor field.
data MuCode
    = MCBaseNoEx
    | MCBaseEx
    | MCSelf
    | MCList ExtSizeExpr MuCode
    | MCProd MuCode MuCode
    | MCArr MuCode
    deriving (Eq, Show)

-- | Helper compiling a recursive inductive constructor field when @mentionsDecl d f@ is 'True'.
muFieldCodeRec :: Nat -> STy -> MuCode
muFieldCodeRec _ (STMu _ _ _) = MCSelf
muFieldCodeRec d (STList s inner) = MCList s (muFieldCode d True inner)
muFieldCodeRec d (STProd a b) = MCProd (muFieldCode d True a) (muFieldCode d True b)
muFieldCodeRec d (STArr _ b) = MCArr (muFieldCode d True b)
muFieldCodeRec _ _ = MCBaseEx

-- | Helper dispatching 'muFieldCode' on @mentionsDecl d f@.
muFieldCodeIf :: Bool -> Nat -> STy -> MuCode
muFieldCodeIf False _ _ = MCBaseEx
muFieldCodeIf True d f = muFieldCodeRec d f

-- | Compile an inductive constructor field to its 'MuCode'.
muFieldCode :: Nat -> Bool -> STy -> MuCode
muFieldCode _ False _ = MCBaseNoEx
muFieldCode d True f = muFieldCodeIf (mentionsDecl d f) d f

-- | Compile a list of inductive constructor fields to 'MuCode's.
muFieldsCodes :: Nat -> Bool -> List STy -> List MuCode
muFieldsCodes _ _ [] = []
muFieldsCodes d hasEx (f : fs) = muFieldCode d hasEx f : muFieldsCodes d hasEx fs

-- | Compile one inductive constructor specification to '(Bool, List MuCode)'.
muConCode :: Nat -> SConSpec -> Tuple2 Bool (List MuCode)
muConCode d (MkSCon hasEx fs) = (hasEx, muFieldsCodes d hasEx fs)

-- | Compile all constructors of an inductive declaration to '(Bool, List MuCode)'.
muConsCodes :: Nat -> List SConSpec -> List (Tuple2 Bool (List MuCode))
muConsCodes _ [] = []
muConsCodes d (c : cs) = muConCode d c : muConsCodes d cs

-- | Helper compiling a recursive inductive constructor field tree when @mentionsDecl d f@ is 'True'.
muFieldTreeRec :: Nat -> List STy -> STy -> Bin STy
muFieldTreeRec _ _ (STMu _ _ _) = BEmpty
muFieldTreeRec d args (STList _ inner) = muFieldTree d True args inner
muFieldTreeRec d args (STProd a b) = BNode (muFieldTree d True args a) (muFieldTree d True args b)
muFieldTreeRec d args (STArr a b) = BNode (BLeaf a) (muFieldTree d True args b)
muFieldTreeRec _ args f = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f)

-- | Helper dispatching 'muFieldTree' on @mentionsDecl d f@.
muFieldTreeIf :: Bool -> Nat -> List STy -> STy -> Bin STy
muFieldTreeIf False _ args f = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f)
muFieldTreeIf True d args f = muFieldTreeRec d args f

-- | Compile an inductive constructor field to its base-type 'Bin' tree.
muFieldTree :: Nat -> Bool -> List STy -> STy -> Bin STy
muFieldTree _ False args f = BLeaf (instSTyParams Zero args (EFin Size0) f)
muFieldTree d True args f = muFieldTreeIf (mentionsDecl d f) d args f

-- | Compile a list of inductive constructor fields to a 'Bin' tree.
muFieldsTree :: Nat -> Bool -> List STy -> List STy -> Bin STy
muFieldsTree _ _ _ [] = BEmpty
muFieldsTree d hasEx args (f : fs) = BNode (muFieldTree d hasEx args f) (muFieldsTree d hasEx args fs)

-- | Compile one inductive constructor specification to a 'Bin' tree.
muConTree :: Nat -> List STy -> SConSpec -> Bin STy
muConTree d args (MkSCon hasEx fs) = muFieldsTree d hasEx args fs

-- | Compile all constructors of an inductive declaration to a 'Bin' tree.
muConsTree :: Nat -> List STy -> List SConSpec -> Bin STy
muConsTree _ _ [] = BEmpty
muConsTree d args (c : cs) = BNode (muConTree d args c) (muConsTree d args cs)

-- | Compiled syntactic code for a coinductive constructor field.
data NuCode
    = NCBase
    | NCDelaySelf
    | NCDelayArr
    deriving (Eq, Show)

-- | Helper dispatching 'nuFieldCode' on the codomain of a delayed arrow.
nuDelayArrCode :: STy -> NuCode
nuDelayArrCode (STNu _ _ _) = NCDelayArr
nuDelayArrCode _ = NCBase

-- | Helper dispatching 'nuFieldCode' on the body of a delayed field.
nuDelayCode :: STy -> NuCode
nuDelayCode (STNu _ _ _) = NCDelaySelf
nuDelayCode (STArr _ b) = nuDelayArrCode b
nuDelayCode _ = NCBase

-- | Compile a coinductive constructor field to its 'NuCode'.
nuFieldCode :: STy -> NuCode
nuFieldCode (STDelayed _ inner) = nuDelayCode inner
nuFieldCode _ = NCBase

-- | Compile a list of coinductive constructor fields to 'NuCode's.
nuFieldsCodes :: List STy -> List NuCode
nuFieldsCodes [] = []
nuFieldsCodes (f : fs) = nuFieldCode f : nuFieldsCodes fs

-- | Compile one coinductive constructor specification to 'List NuCode'.
nuConCode :: SConSpec -> List NuCode
nuConCode (MkSCon _ fs) = nuFieldsCodes fs

-- | Compile all constructors of a coinductive declaration to 'List (List NuCode)'.
nuConsCodes :: List SConSpec -> List (List NuCode)
nuConsCodes [] = []
nuConsCodes (c : cs) = nuConCode c : nuConsCodes cs

-- | Helper dispatching 'nuFieldTree' on the codomain of a delayed arrow.
nuDelayArrTree :: List STy -> ExtSizeExpr -> STy -> STy -> Bin STy
nuDelayArrTree _ _ a (STNu _ _ _) = BLeaf a
nuDelayArrTree args s a b = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (STDelayed s (STArr a b)))

-- | Helper dispatching 'nuFieldTree' on the body of a delayed field.
nuDelayTree :: List STy -> ExtSizeExpr -> STy -> Bin STy
nuDelayTree _ _ (STNu _ _ _) = BEmpty
nuDelayTree args s (STArr a b) = nuDelayArrTree args s a b
nuDelayTree args s inner = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) (STDelayed s inner))

-- | Compile a coinductive constructor field to its 'Bin' tree.
nuFieldTree :: List STy -> STy -> Bin STy
nuFieldTree args (STDelayed s inner) = nuDelayTree args s inner
nuFieldTree args f = BLeaf (instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f)

-- | Compile a list of coinductive constructor fields to a 'Bin' tree.
nuFieldsTree :: List STy -> List STy -> Bin STy
nuFieldsTree _ [] = BEmpty
nuFieldsTree args (f : fs) = BNode (nuFieldTree args f) (nuFieldsTree args fs)

-- | Compile one coinductive constructor specification to a 'Bin' tree.
nuConTree :: List STy -> SConSpec -> Bin STy
nuConTree args (MkSCon _ fs) = nuFieldsTree args fs

-- | Compile all constructors of a coinductive declaration to a 'Bin' tree.
nuConsTree :: List STy -> List SConSpec -> Bin STy
nuConsTree _ [] = BEmpty
nuConsTree args (c : cs) = BNode (nuConTree args c) (nuConsTree args cs)

-- | Extract the constructor list of an 'SDecl'.
declCons :: SDecl -> List SConSpec
declCons (MkSDecl _ _ cons) = cons

-- | Helper dispatching 'lookupDeclCons' on the declaration index @Nat@.
lookupDeclConsAt :: SDecl -> SSig -> Nat -> List SConSpec
lookupDeclConsAt d _ Zero = declCons d
lookupDeclConsAt _ ds (Succ i) = lookupDeclCons ds i

-- | Look up the constructor list of declaration @d@ in @sig@.
lookupDeclCons :: SSig -> Nat -> List SConSpec
lookupDeclCons [] _ = []
lookupDeclCons (d : ds) i = lookupDeclConsAt d ds i

-- | Compiled inductive constructor codes for declaration @d@.
type MuDeclCodes sig d = muConsCodes d (lookupDeclCons sig d)

-- | Compiled inductive base-type tree for declaration @d@ at payload arguments @args@.
type MuDeclTree sig d args = muConsTree d args (lookupDeclCons sig d)

-- | Compiled coinductive constructor codes for declaration @d@.
type NuDeclCodes sig d = nuConsCodes (lookupDeclCons sig d)

-- | Compiled coinductive base-type tree for declaration @d@ at payload arguments @args@.
type NuDeclTree sig d args = nuConsTree args (lookupDeclCons sig d)

-- | Lift 'LE' past one 'Succ' when building @LTNat@.
ltNeq :: LTNat a b -> eqNat b a :~: False
ltNeq (LESucc LEZero) = Refl
ltNeq (LESucc (LESucc p)) = ltNeq (LESucc p)

-- | A non-recursive 'PosSTy' below @bound@ never mentions @bound@.
posNoSelf :: PosSTy sig bound sizeDepth arity t -> mentionsDecl bound t :~: False
posNoSelf (PSTVar _) = Refl
posNoSelf PSTUnit = Refl
posNoSelf PSTBool = Refl
posNoSelf PSTNat = Refl
posNoSelf (PSTProd pa pb) = case posNoSelf pa of
    Refl -> case posNoSelf pb of Refl -> Refl
posNoSelf (PSTArr pa pb) = case posNoSelf pa of
    Refl -> case posNoSelf pb of Refl -> Refl
posNoSelf (PSTList _ pa) = posNoSelf pa
posNoSelf (PSTMu lt _ _ _ pas) = case ltNeq lt of
    Refl -> posNoSelfList pas
posNoSelf (PSTNu lt _ _ _ pas) = case ltNeq lt of
    Refl -> posNoSelfList pas

-- | Pointwise 'posNoSelf' on payload lists.
posNoSelfList :: PosSTys sig bound sizeDepth arity ts -> mentionsDeclList bound ts :~: False
posNoSelfList PSTsNil = Refl
posNoSelfList (PSTsCons p ps) = case posNoSelf p of
    Refl -> posNoSelfList ps

-- | 'lookupDeclCons' agrees with 'Lookup' in @sig@.
lookupDeclConsEq :: Lookup sig d (MkSDecl kind arity cons) -> lookupDeclCons sig d :~: cons
lookupDeclConsEq LHere = Refl
lookupDeclConsEq (LThere l) = lookupDeclConsEq l

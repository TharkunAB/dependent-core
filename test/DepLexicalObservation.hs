{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Observe local heads under an unresolved inner package and a diverging outer package.
module DepLexicalObservation where

import DHCore.Dep.Fresh (fTyTMatchability)
import DHCore.Dep.ScopedSelector.Nesting (Frames (..), Nested (..))
import DHCore.Dep.ScopedSelector.Principal
import DHCore.Dep.Step (Value (..))
import DHCore.Dep.StrictFields (FieldsReady (..))
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (..))

type Flag = TMatchability
type K = KVal Flag
type Schema = TExists ExplicitExists K Flag
type Outer = EFix Schema (EVar Zero)
type One = Succ Zero
type Two = Succ One
type Three = Succ Two
type Inner = EPack Schema (TVar One) (EVar Zero)
type Packages = [Inner, Outer]
type Local = [ETerm Flag, EType K, ETerm Flag, EType K]

-- | The inner witness and field refer to the unobserved outer package.
frames :: Frames sig [] Flag Packages Local Flag
frames =
    Push
        (TyPack (KExists (WfKTy (KRepBoxed KLevVal) KMatchability) KMatchability) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMatchability))) (TyVar EHere))
        (Push (TyFix (KExists (WfKTy (KRepBoxed KLevVal) KMatchability) KMatchability) (TyVar EHere)) Base)

type Body = ECaseMatch (EVar One) Flag (EVar One) (EVar Three)
type Redex = EApp (ELam ModeP TMultMany Flag Body) (EVar Zero)
type After = ECaseMatch (EVar Zero) Flag (EVar Zero) (EVar Two)

-- | Beta leaves both copies of the inner field and the distinct outer field in scope.
duplicate :: Observed [] [] Flag Packages Redex After
duplicate =
    observe
        []
        []
        [EPack (TExists ExplicitExists (kVal TMatchability) TMatchability) (TVar (Succ Zero)) (EVar Zero), EFix (TExists ExplicitExists (kVal TMatchability) TMatchability) (EVar Zero)]
        (EApp (ELam ModeP TMultMany TMatchability (ECaseMatch (EVar (Succ Zero)) TMatchability (EVar (Succ Zero)) (EVar (Succ (Succ (Succ Zero)))))) (EVar Zero))
        (Nested frames (TyApp (TyLam KMultMany (ICRBoxed ICLev) KMatchability (TyCaseMatch (TyVar (EThere EHere)) (liftedResult KMatchability) (TyVar (EThere EHere)) (TyVar (EThere (EThere (EThere EHere))))) fTyTMatchability (liftedResult KMatchability)) (TyVar EHere)))
        Apply

type Returned = EUnpackPack TMultMany Schema (TVar One) (EMatch Matchable) (EVar Zero)

-- | The visibly returned package has a local witness. Its payload can be selected before the original package terminates.
returned :: Observed [] [] Flag Packages Returned (EMatch Matchable)
returned =
    observe
        []
        []
        [EPack (TExists ExplicitExists (kVal TMatchability) TMatchability) (TVar (Succ Zero)) (EVar Zero), EFix (TExists ExplicitExists (kVal TMatchability) TMatchability) (EVar Zero)]
        (EUnpackPack TMultMany (TExists ExplicitExists (kVal TMatchability) TMatchability) (TVar (Succ Zero)) (EMatch Matchable) (EVar Zero))
        (Nested frames (TyUnpackPack KMultMany (Is TMatchability) (TyPack (KExists (WfKTy (KRepBoxed KLevVal) KMatchability) KMatchability) (KVarT (EThere EHere) (WKHeadVal (liftedResult KMatchability))) TyMatch) (TyVar EHere)))
        (OpenReturned VMatch)

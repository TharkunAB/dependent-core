{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Check constructor arguments in declaration order.
module DHCore.Dep.Check.Slots (TypeChecks (..), TypedCheckM (..), TermChecksM (..), TermChecks, CoArgChecks (..), checkSlots) where

import Control.Monad.Chain.Dependent (bindMaybeDep2, (>>=?))
import DHCore.Dep.Eq (eqTy)
import DHCore.Dep.Rel (relWkKind)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | One kind check per original type child, in source order.
data TypeChecks sig g ts where
    NoTypeChecks :: TypeChecks sig g []
    CheckType ::
        Is t ->
        (foreach (k :: Kind) -> Maybe (HasKind sig g t k)) ->
        TypeChecks sig g ts ->
        TypeChecks sig g (t : ts)

-- | A checked expression paired with the runtime sort of its expected type.
data TypedCheckM (m :: EvalMode) sig g e t where
    TypedCheck :: foreach (h :: Ty) -> HasTypeM m sig g e t -> RuntimeType sig g h t -> TypedCheckM m sig g e t

-- | Store the field or alternative and its expected-type check.
data TermChecksM (m :: EvalMode) sig g es where
    NoTermChecks :: TermChecksM m sig g []
    CheckTerm :: Is e -> (foreach (t :: Ty) -> Maybe (TypedCheckM m sig g e t)) -> TermChecksM m sig g es -> TermChecksM m sig g (e : es)

type TermChecks = TermChecksM Runtime

-- | A constructor equation requires a nominal or representational argument.
data CoArgChecks sig g args where
    NoCoArgChecks :: CoArgChecks sig g []
    CheckNom :: Is c -> (foreach (l :: Ty) (r :: Ty) -> Maybe (CoHas sig g c l r)) -> CoArgChecks sig g cs -> CoArgChecks sig g (RANom c : cs)
    CheckRep :: (foreach (l :: Ty) (r :: Ty) -> Maybe (RCoHas sig g c l r)) -> CoArgChecks sig g cs -> CoArgChecks sig g (RARep c : cs)
    CheckSizeOrd :: (foreach (p :: Ty) -> Maybe (SizeOrdHas sig g ev p)) -> CoArgChecks sig g cs -> CoArgChecks sig g (RASizeOrd ev : cs)
    CheckSizeSub :: CoArgChecks sig g (RASizeSub sc : cs)
    PhantomArg :: CoArgChecks sig g (RAPhant l r : cs)

-- | Consume the check for the argument required by each constructor slot.
checkSlots ::
    foreach (g :: List Entry) (slots :: List Slot) ->
    TypeChecks sig g xs ->
    CoArgChecks sig g kos ->
    TermChecksM m sig g es ->
    foreach (env :: List Arg) -> Maybe (SlotsOkM m sig g slots xs kos es env)
checkSlots _ [] NoTypeChecks NoCoArgChecks NoTermChecks _ = Just SlotsNil
checkSlots g (SEx k : slots) (CheckType (Is x) atKind xs) kos es env =
    bindMaybeDep2 (atKind (substParamsKindD Zero env k)) (checkSlots g slots xs kos es (ArgTy x : env)) (\d ds -> Just (SlotsEx d ds))
checkSlots g (SEq _ _ (MkEqn l r) : slots) xs (CheckNom (Is c) atEnds kos) es env =
    bindMaybeDep2 (atEnds (substParamsD Zero env l) (substParamsD Zero env r)) (checkSlots g slots xs kos es (ArgCo c : env)) (\d ds -> Just (SlotsEq d ds))
checkSlots g (SEqR (MkEqn l r) : slots) xs (CheckRep atEnds kos) es env =
    bindMaybeDep2 (atEnds (substParamsD Zero env l) (substParamsD Zero env r)) (checkSlots g slots xs kos es env) (\d ds -> Just (SlotsEqR d ds))
checkSlots g (SPrimField p : slots) xs kos (CheckTerm _ atType es) env =
    bindMaybeDep2 (atType (TPrim p)) (checkSlots g slots xs kos es env) (\(TypedCheck _ d _) ds -> Just (SlotsPrim d ds))
checkSlots g (SSizeOrd rel s l r : slots) xs (CheckSizeOrd atPred kos) es env =
    bindMaybeDep2 (atPred (sizeOrdPred rel s (substParamsD Zero env l) (substParamsD Zero env r))) (checkSlots g slots xs kos es env) (\d ds -> Just (SlotsSizeOrd d ds))
checkSlots g (SField _ f : slots) xs kos (CheckTerm (Is e) atType es) env =
    atType (substParamsD Zero env f) >>=? \(TypedCheck h d (RuntimeType _ kt)) ->
        eqTy h typeHeadLifted >>=? \Refl ->
            checkSlots g slots xs kos es (ArgTy (reflect e) : env) >>=? \ds ->
                Just (SlotsField (relWkKind g kt) d ds)
checkSlots _ _ _ _ _ _ = Nothing

-- | Keep the constructor count when lowering an unboxed sum to Scott code.
module DHCoreHost.SumLowering (eraseForLowering) where

import DHCore.Dep.EraseThm.Step (RTerm, eraseTerm)
import DHCore.Dep.Syntax (Expr (..), TermMode (..), Ty (..), shiftE)
import DHCoreHost.Traverse (mapUnboxedSumConstructors, toNat)
import Data.List (foldl')
import Data.Nat.Dependent (Nat (..), natToInt)

{- Note [Unboxed sums in executable lowering]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Runtime erasure needs only a tag because its case rule selects from the
actual arm list. Scott code applies all alternatives to the constructor,
so the constructor must bind one argument per declared alternative.

The kernel erasure theorem applies to 'eraseTerm' on the original
expression. This module uses the checked sum constructor's type list
for host lowering, then erases the introduced lambda annotations. The
reference evaluator and the verified compiler use the original erasure.
-}

-- | Erase checked code for the host combinator and BLC translators.
eraseForLowering :: Expr -> RTerm
eraseForLowering = eraseTerm . mapUnboxedSumConstructors scottSum
  where
    scottSum _ alternatives tag payload = foldr addBinder selected alternatives
      where
        selected = EApp (EVar (toNat (length alternatives - 1 - natToInt tag))) shifted
        shifted = foldl' (\body _ -> shiftE Zero body) payload alternatives
        addBinder _ = ELam ModeP TMultMany TMatchability

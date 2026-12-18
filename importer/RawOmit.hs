-- | Check omission before Core reaches the importer.
module RawOmit (run) where

import Control.Monad (unless)
import DHCore.DepImport.CoreCase (isWiredCaseFailure)
import DHCoreHost.GhcExport (omitBind)
import GHC.Builtin.WiredIn.Prim (intPrimTy)
import GHC.Builtin.WiredIn.Types (boolTy, manyDataConTy, trueDataCon, unitTy)
import qualified GHC.Core as Core
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.FVs (exprFreeVars)
import GHC.Core.Make (mkRuntimeErrorApp, pAT_ERROR_ID)
import GHC.Core.TyCo.Rep (mkVisFunTyManyU)
import GHC.Data.FastString (fsLit)
import GHC.Types.Id (asJoinId, idType, mkSysLocal, setIdType)
import GHC.Types.Literal (mkLitIntUnchecked)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var.Set (elemVarSet)

-- | Preserve default coverage, exact failure identity and local binding scope.
run :: IO ()
run = do
    [inputU, matchU, deadU, fakeU, argU, joinU, topU] <- take 7 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'o'
    let local name u = mkSysLocal (fsLit name) u manyDataConTy
        input = local "input" inputU intPrimTy
        match = local "match" matchU intPrimTy
        dead = local "dead" deadU boolTy
        fake = local "patError" fakeU boolTy
        arg = local "arg" argU boolTy
        join = asJoinId (local "join" joinU (mkVisFunTyManyU boolTy boolTy)) 1
        top = local "top" topU boolTy
        zero = Core.LitAlt (mkLitIntUnchecked 0)
        fallback = Core.Alt Core.DEFAULT [] yes
        yes = Core.Var (dataConWorkId trueDataCon)
        failure = Core.Case (mkRuntimeErrorApp pAT_ERROR_ID boolTy "omitted arm") dead boolTy []
        sentinel v = Core.Case (mkRuntimeErrorApp v unitTy "omitted arm") (setIdType dead unitTy) boolTy []
        fakeFailure = Core.Case (Core.Var fake) dead boolTy []
        jump = Core.App (Core.Var join) yes
        arm = Core.Alt zero []
        select = Core.Case (Core.Var input) match boolTy
        bind = Core.Let (Core.NonRec join (Core.Lam arg failure))
        omit e = case omitBind [] (Core.NonRec top e) of
            Core.NonRec _ out -> out
            _ -> error "expected one nonrecursive Core binding"
        tags (Core.Case _ _ _ alts) = [tag | Core.Alt tag _ _ <- alts]
        tags _ = error "expected Core case"
    unless (isWiredCaseFailure boolTy (sentinel pAT_ERROR_ID)) $
        fail "expected a wired match failure"
    unless (not (isWiredCaseFailure boolTy (sentinel (setIdType fake (idType pAT_ERROR_ID))))) $
        fail "failure recognition accepted a local Id with the same spelling and type"
    unless (not (isWiredCaseFailure boolTy (sentinel (setIdType pAT_ERROR_ID boolTy)))) $
        fail "failure recognition accepted a wired Id with a different type"
    unless (tags (omit (select [fallback, arm failure])) == [Core.DEFAULT, zero]) $
        fail "omission extended DEFAULT to an explicitly matched literal"
    unless (tags (omit (select [arm failure])) == []) $
        fail "omission kept a genuine failure without a fallback"
    unless (tags (omit (select [arm fakeFailure])) == [zero]) $
        fail "omission matched a local Id by the spelling of patError"
    case omit (bind (select [fallback, arm jump])) of
        Core.Let (Core.NonRec b _) e
            | b == join && join `elemVarSet` exprFreeVars e && tags e == [Core.DEFAULT, zero] -> pure ()
        _ -> fail "omission deleted a failure join that a kept alternative still uses"
    unless (tags (omit (bind (select [arm jump]))) == []) $
        fail "omission kept a failure join after dropping its only use"
    putStrLn "PASS omission preserves default coverage and retained binders"

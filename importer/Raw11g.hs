{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Raw Core accepting and rejecting controls for Slice 11g importer coverage:

  1. Computed-index @DEFAULT [cv]@ alias proofs ('isNativeIndexAliasAlt'):
     valid alias checks in the kernel; swapped endpoints, forged right-hand
     side, multi-binder @DEFAULT@, and escaping alias binder fail closed.
  2. Dead vs live trailing proof binders on non-vanilla GADT constructors:
     dead trailing proof checks in 'DepIndexAlias'; live trailing proof fails
     closed.
  3. Inlined transparent helper axiom reductions ('DepInlineHelperAxiom'):
     valid helper reductions check; forged reduction fails closed.
  4. 'trTransCo' / 'bridgeCastTy' cast-proof bridging:
     distinct 'TCast' proofs ('CoGReflFun') and casted 'TFam' arguments
     ('CoFamilyCong') bridge and check in the kernel; mismatched non-cast
     middles fail closed.
  5. Global 'R.TermVarTy' resolution:
     unbound global source-table 'Id' resolves and checks; unbound
     'WithheldBodyId' and unbound non-source-table 'Id' fail closed.
  6. Type lets and coercion lets ('Core.Let' on 'isTyVar' / 'isCoVar'):
     valid type let, nominal coercion let, and representational coercion let
     check in the kernel; kind mismatch, unboxed type let, role/type mismatch,
     phantom coercion let, recursive coercion let, and dead forged coercion
     let fail closed.
  7. Non-reflexive representational 'R.InstCo' (homogeneous and heterogeneous
     value-kind): valid instantiations check in the kernel; non-nominal
     argument coercion and forged argument coercion fail closed.
  8. Representational 'R.AppCo' over 'R.CoercionTy': valid nominal-head
     coercion-argument application checks in the kernel; non-nominal head,
     forged inner coercion, and non-nominal argument coercion fail closed.
  9. Non-reflexive built-in rules ('ScopedLambdaClosure', 'FromNaturalNum')
     and retained-field / non-value promoted constructor coercions:
     valid non-reflexive 'ScopedLambdaClosure', retained-field promoted
     constructor, and 'KType'-changing promoted pair coercion check in the
     kernel; forged premise 1, forged premise 2, invalid 'FromNaturalNum',
     and non-nominal promoted constructor coercion fail closed.
-}
module Raw11g (run) where

import Control.Monad (foldM, unless)
import DHCore.Dep.Check (Checked (..), checkClosed)
import DHCore.DepImport (
    Binding (..),
    ExtEnv (..),
    Imported (..),
    importBinds,
    importBindsForFamilies,
 )
import DHCoreHost.CheckedEnv (CheckOutcome (..), CheckedEnv, checkAndExtendEnv, initCheckedEnv)
import DHCoreHost.GhcExport (CompiledCore (..), compileToDependentCore)
import DHCoreHost.OHS (OhsStatus (..))
import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import GHC.Builtin.CoercionRules (builtInCoAxiomRules, fromNaturalNumName)
import GHC.Builtin.WiredIn.Prim (intPrimTy)
import GHC.Builtin.WiredIn.Types (
    boolTy,
    liftedTypeKind,
    manyDataConTy,
    matchabilityTy,
    matchableDataConTy,
    trueDataCon,
    trueDataConId,
    tupleDataCon,
    tupleTyCon,
    unmatchableDataConTy,
 )
import GHC.Core qualified as C
import GHC.Core.Coercion (mkReflCo)
import GHC.Core.Coercion.Axiom (CoAxiomRule (..))
import GHC.Core.DataCon (DataCon, promoteDataCon)
import GHC.Core.Predicate (mkNomEqPred, mkReprEqPred)
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.TyCon (TyCon, tyConDataCons)
import GHC.Core.Type (mkAppTy, mkTyConApp, mkTyVarTy, splitFunTys, splitTyConApp_maybe, typeKind)
import GHC.Core.Unfold (defaultUnfoldingOpts)
import GHC.Core.Unfold.Make (mkSimpleUnfolding)
import GHC.Data.FastString (fsLit)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Basic (Boxity (Boxed))
import GHC.Types.Id (Id, idName, idType, mkGlobalId, mkSysLocal, setIdUnfolding, sourceTableId_maybe)
import GHC.Types.Id.Info (IdDetails (..), vanillaIdInfo)
import GHC.Types.Name (getOccString, mkExternalName, mkOccName, mkSystemName, mkSystemVarName, nameModule, varName)
import GHC.Types.Name.Occurrence (mkTyVarOcc)
import GHC.Types.SrcLoc (noSrcSpan)
import GHC.Types.Unique.FM (lookupUFM)
import GHC.Types.Unique.Supply (mkSplitUniqSupplyGrimily, uniqsFromSupply)
import GHC.Types.Var (VarBndr (Bndr), coreTyLamForAllTyFlag, mkCoVar, mkTyVar, setIdDetails)
import System.Directory (createDirectoryIfMissing)
import System.FilePath ((</>))

-- | Build a nominal forged 'AxiomCo' claiming @l ~ r@ to test fail-closed rejection.
mkForgedEq :: R.Type -> R.Type -> R.Coercion
mkForgedEq l r =
    R.AxiomCo (BuiltInRule (fsLit "raw-11g-probe") R.Nominal [] (\_ -> Just (Pair l r))) []

-- | Peel leading 'ForAllTy', 'DepFunTy', and 'FunTy' binders to reach the result type.
peelResultTy :: R.Type -> R.Type
peelResultTy (R.ForAllTy _ _ body) = peelResultTy body
peelResultTy (R.DepFunTy _ _ body) = peelResultTy body
peelResultTy (R.FunTy _ _ _ _ body) = peelResultTy body
peelResultTy t = t

-- | Extract the first two constructors of a datatype, failing cleanly if absent.
twoDataCons :: String -> TyCon -> IO (DataCon, DataCon)
twoDataCons label tc = case tyConDataCons tc of
    c0 : c1 : _ -> pure (c0, c1)
    _ -> fail ("Raw11g: expected at least two constructors for " ++ label)

-- | Extract the first constructor of a datatype, failing cleanly if absent.
firstDataCon :: String -> TyCon -> IO DataCon
firstDataCon label tc = case tyConDataCons tc of
    c0 : _ -> pure c0
    [] -> fail ("Raw11g: expected at least one constructor for " ++ label)

-- | Find a top-level binder by occurrence name in a compiled Core program.
findTopId :: String -> [C.CoreBind] -> IO Id
findTopId occ binds = case [v | v <- concatMap C.bindersOf binds, getOccString v == occ] of
    v : _ -> pure v
    [] -> fail ("Raw11g: missing top-level binder " ++ occ)

{- | Check every binding in @binds@ through the kernel telescope ('CheckedEnv'),
expecting every listed @acceptNames@ binding to pass.
-}
checkAllPass :: String -> CompiledCore -> ExtEnv -> [C.CoreBind] -> [String] -> IO ()
checkAllPass label cc ext binds acceptNames =
    case importBindsForFamilies (ccPlatform cc) (ccFamilies cc) ext binds of
        Left err -> fail ("Raw11g (" ++ label ++ "): import failed: " ++ err)
        Right (Imported sig bs) -> do
            cenv0 <- either (fail . (("Raw11g (" ++ label ++ "): ") ++)) pure (initCheckedEnv False False False sig)
            checked <- foldM step (cenv0, []) bs
            let passed = snd checked
            mapM_
                ( \nm ->
                    unless (nm `elem` passed) $
                        fail ("Raw11g (" ++ label ++ "): expected binding did not pass: " ++ nm)
                )
                acceptNames
  where
    step :: (CheckedEnv, [String]) -> Binding -> IO (CheckedEnv, [String])
    step (cenv, acc) (Binding nm tyRes exprRes tr) = do
        ty <- either (fail . (("Raw11g (" ++ label ++ " " ++ nm ++ " ty): ") ++)) pure tyRes
        expr <- either (fail . (("Raw11g (" ++ label ++ " " ++ nm ++ " expr): ") ++)) pure exprRes
        let st = if tr then OhsTransparent else OhsVerified
        case checkAndExtendEnv cenv nm st ty expr of
            CheckPassed cenv' _ _ -> pure (cenv', nm : acc)
            CheckFailed _ msg -> fail ("Raw11g (" ++ label ++ " " ++ nm ++ "): kernel rejected: " ++ msg)
            CheckScopeError msg -> fail ("Raw11g (" ++ label ++ " " ++ nm ++ "): scope error: " ++ msg)

{- | Check prefix bindings through 'CheckedEnv' and require the final binding
@target@ to fail either translation (matching @needle@) or the kernel check.
-}
checkLastRejects :: String -> CompiledCore -> ExtEnv -> [C.CoreBind] -> String -> String -> IO ()
checkLastRejects label cc ext binds target needle =
    case importBindsForFamilies (ccPlatform cc) (ccFamilies cc) ext binds of
        Left err ->
            unless (null needle || needle `isInfixOf` err) $
                fail ("Raw11g (" ++ label ++ "): unexpected import error: " ++ err)
        Right (Imported sig bs) -> do
            cenv0 <- either (fail . (("Raw11g (" ++ label ++ "): ") ++)) pure (initCheckedEnv False False False sig)
            go cenv0 False bs
  where
    go _ True [] = pure ()
    go _ False [] = fail ("Raw11g (" ++ label ++ "): missing target binding " ++ target)
    go cenv seen (Binding nm tyRes exprRes tr : rest)
        | nm == target = case (tyRes, exprRes) of
            (Left err, _) -> checkNeedle err >> go cenv True rest
            (_, Left err) -> checkNeedle err >> go cenv True rest
            (Right ty, Right expr) -> do
                let st = if tr then OhsTransparent else OhsVerified
                case checkAndExtendEnv cenv nm st ty expr of
                    CheckPassed{} -> fail ("Raw11g (" ++ label ++ "): kernel unexpectedly accepted " ++ target)
                    CheckFailed _ _ -> go cenv True rest
                    CheckScopeError _ -> go cenv True rest
        | otherwise = do
            ty <- either (fail . (("Raw11g (" ++ label ++ " prefix " ++ nm ++ " ty): ") ++)) pure tyRes
            expr <- either (fail . (("Raw11g (" ++ label ++ " prefix " ++ nm ++ " expr): ") ++)) pure exprRes
            let st = if tr then OhsTransparent else OhsVerified
            case checkAndExtendEnv cenv nm st ty expr of
                CheckPassed cenv' _ _ -> go cenv' seen rest
                CheckFailed _ msg -> fail ("Raw11g (" ++ label ++ " prefix " ++ nm ++ "): kernel rejected: " ++ msg)
                CheckScopeError msg -> fail ("Raw11g (" ++ label ++ " prefix " ++ nm ++ "): scope error: " ++ msg)
    checkNeedle err =
        unless (null needle || needle `isInfixOf` err) $
            fail ("Raw11g (" ++ label ++ "): unexpected rejection for " ++ target ++ ": " ++ err)

-- | Run all Slice 11g raw Core controls.
run :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> IO ()
run libdir outDir aliasFile helperFile globalFile = do
    let aliasOut = outDir </> "alias-o0"
        helperOut = outDir </> "helper-o0"
        globalOut = outDir </> "global-o0"
    createDirectoryIfMissing True aliasOut
    createDirectoryIfMissing True helperOut
    createDirectoryIfMissing True globalOut
    ccAlias <- compileToDependentCore [] libdir aliasOut 0 aliasFile
    ccHelper <- compileToDependentCore [] libdir helperOut 0 helperFile
    ccGlobal <- compileToDependentCore [] libdir globalOut 0 globalFile
    checkAliasControls ccAlias
    checkHelperControls ccHelper
    checkTransCastBridgeControls ccGlobal
    checkGlobalTermVarControls ccGlobal
    checkTypeAndCoercionLetControls ccGlobal
    checkRepInstCoControls ccGlobal
    checkCoercionTyAppControls ccGlobal
    checkPromotedNonValueControls ccGlobal
    checkBuiltinAndRetainedControls libdir outDir
    putStrLn "PASS Raw11g"

-- | Controls 1 and 2: DEFAULT [cv] alias proofs and dead vs live non-vanilla GADT proof binders.
checkAliasControls :: CompiledCore -> IO ()
checkAliasControls cc = do
    let binds = ccBinds cc
        ext = ccExtEnv cc
    cmpNatId <- findTopId "cmpNat" binds
    ordWId <- findTopId "cmpOrdW" binds
    mergeId <- findTopId "mergeGHeap" binds
    ordWTc <- case splitTyConApp_maybe (peelResultTy (idType ordWId)) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract OrdW TyCon"
    ord3Tc <- case splitTyConApp_maybe (peelResultTy (idType cmpNatId)) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract Ord3 TyCon"
    natTc <- case splitFunTys (idType cmpNatId) of
        (_, arg0 : _, _) -> case splitTyConApp_maybe (R.scaledThing arg0) of
            Just (tc, _) -> pure tc
            Nothing -> fail "Raw11g: cannot extract Nat TyCon"
        _ -> fail "Raw11g: cmpNat missing argument"
    (gheapTc, gEmptyDc) <- findGHeap (idType mergeId)
    (l3Dc, e3Dc) <- twoDataCons "Ord3" ord3Tc
    zDc <- firstDataCon "Nat" natTc
    let ord3Ty = mkTyConApp ord3Tc []
        natTy = mkTyConApp natTc []
        l3Ty = mkTyConApp (promoteDataCon l3Dc) []
        e3Ty = mkTyConApp (promoteDataCon e3Dc) []
        zTy = mkTyConApp (promoteDataCon zDc) []
        ordWConTy idx = mkTyConApp ordWTc [idx]
    [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19] <-
        take 19 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'a'
    let cmpTy = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy natTy (R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy natTy ord3Ty)
        cmpVar = mkSysLocal (fsLit "cmp") u1 manyDataConTy cmpTy
        xVar = mkSysLocal (fsLit "x") u2 manyDataConTy natTy
        yVar = mkSysLocal (fsLit "y") u3 manyDataConTy natTy
        scrut = C.App (C.App (C.Var cmpVar) (C.Var xVar)) (C.Var yVar)
        idxTy = R.AppTy (R.TermAppTy cmpVar (R.TermVarTy xVar)) (R.TermVarTy yVar)
        bVar = mkSysLocal (fsLit "call_idx") u4 manyDataConTy ord3Ty
        cvOk = mkCoVar (mkSystemVarName u5 (fsLit "coOk")) (mkNomEqPred (R.TermVarTy bVar) idxTy)
        cvSwap = mkCoVar (mkSystemVarName u6 (fsLit "coSwap")) (mkNomEqPred idxTy (R.TermVarTy bVar))
        cvWrong = mkCoVar (mkSystemVarName u7 (fsLit "coWrong")) (mkNomEqPred (R.TermVarTy bVar) l3Ty)
        cvExtra = mkCoVar (mkSystemVarName u8 (fsLit "coExtra")) (mkNomEqPred e3Ty e3Ty)
        wVar = mkSysLocal (fsLit "w") u9 manyDataConTy (ordWConTy idxTy)
        bodyOk =
            C.Cast
                (C.Cast (C.Var wVar) (R.SubCo (R.TyConAppCo R.Nominal ordWTc [R.SymCo (R.CoVarCo cvOk)])))
                (R.SubCo (R.TyConAppCo R.Nominal ordWTc [R.CoVarCo cvOk]))
        mkAliasBind u nm alts caseResTy outerResTy =
            let rhs =
                    C.Lam cmpVar
                        $ C.Lam xVar
                        $ C.Lam yVar
                        $ C.Lam wVar
                        $ C.Case scrut bVar caseResTy alts
                ty =
                    R.DepFunTy R.DepFunVisible cmpVar
                        $ R.DepFunTy R.DepFunVisible xVar
                        $ R.DepFunTy R.DepFunVisible yVar
                        $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (ordWConTy idxTy) outerResTy
             in C.NonRec (mkSysLocal (fsLit nm) u manyDataConTy ty) rhs
        resGood = ordWConTy idxTy
        bOk = mkAliasBind u10 "aliasOk" [C.Alt C.DEFAULT [cvOk] bodyOk] resGood resGood
        bSwap = mkAliasBind u11 "aliasSwapped" [C.Alt C.DEFAULT [cvSwap] (C.Var wVar)] resGood resGood
        bWrong = mkAliasBind u12 "aliasWrongRhs" [C.Alt C.DEFAULT [cvWrong] (C.Var wVar)] resGood resGood
        bMulti = mkAliasBind u13 "aliasMultiBndr" [C.Alt C.DEFAULT [cvOk, cvExtra] (C.Var wVar)] resGood resGood
        bEscape = mkAliasBind u14 "aliasEscape" [C.Alt C.DEFAULT [cvOk] (C.Var wVar)] (ordWConTy (R.TermVarTy bVar)) resGood
        hVar = mkSysLocal (fsLit "h") u15 manyDataConTy (mkTyConApp gheapTc [natTy, R.TermVarTy cmpVar, R.TermVarTy xVar, zTy])
        coEq = mkCoVar (mkSystemVarName u16 (fsLit "coEq")) (mkNomEqPred zTy zTy)
        coLive = mkCoVar (mkSystemVarName u17 (fsLit "coLive")) (mkNomEqPred (R.TermVarTy hVar) (R.TermVarTy hVar))
        wildH = mkSysLocal (fsLit "wildH") u18 manyDataConTy (idType hVar)
        liveBody = C.Cast (C.Var trueDataConId) (R.SubCo (R.CoVarCo coLive))
        gheapLiveRhs =
            C.Lam cmpVar
                $ C.Lam xVar
                $ C.Lam hVar
                $ C.Case (C.Var hVar) wildH boolTy [C.Alt (C.DataAlt gEmptyDc) [coEq, coLive] liveBody]
        gheapLiveTy =
            R.DepFunTy R.DepFunVisible cmpVar
                $ R.DepFunTy R.DepFunVisible xVar
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (idType hVar) boolTy
        bLiveGadt = C.NonRec (mkSysLocal (fsLit "liveNonVanillaProof") u19 manyDataConTy gheapLiveTy) gheapLiveRhs
    checkAllPass "alias-accept" cc ext (binds ++ [bOk]) ["cmpOrdW", "transOrd", "mergeGHeap", "aliasOk"]
    checkLastRejects "alias-swapped" cc ext (binds ++ [bSwap]) "aliasSwapped" "left side must name the case binder"
    checkLastRejects "alias-wrong-rhs" cc ext (binds ++ [bWrong]) "aliasWrongRhs" "disagrees with scrutinee index"
    checkLastRejects "alias-multi-bndr" cc ext (binds ++ [bMulti]) "aliasMultiBndr" "invalid DEFAULT alternative binders"
    checkLastRejects "alias-escape" cc ext (binds ++ [bEscape]) "aliasEscape" "escapes result type"
    checkLastRejects "live-non-vanilla-proof" cc ext (binds ++ [bLiveGadt]) "liveNonVanillaProof" "retained match on non-vanilla constructor"
  where
    findGHeap = go
      where
        go t = case t of
            R.ForAllTy _ _ body -> go body
            R.DepFunTy _ _ body -> go body
            R.FunTy _ _ _ arg body -> case splitTyConApp_maybe arg of
                Just (tc, _) | getOccString tc == "GHeap" -> (\dc -> (tc, dc)) <$> firstDataCon "GHeap" tc
                _ -> go body
            _ -> fail "Raw11g: cannot locate GHeap TyCon"

-- | Control 3: transparent RHS helper unfolding accepts genuine equations and rejects forged ones.
checkHelperControls :: CompiledCore -> IO ()
checkHelperControls cc = do
    let binds = ccBinds cc
        ext = ccExtEnv cc
    thick2Id <- findTopId "thick2" binds
    thick2Tc <- case sourceTableId_maybe thick2Id of
        Just tc -> pure tc
        Nothing -> fail "Raw11g: thick2 missing SourceTableId"
    let (_, argTys, optRes) = splitFunTys (idType thick2Id)
    natTc <- case argTys of
        arg0 : _ -> case splitTyConApp_maybe (R.scaledThing arg0) of
            Just (tc, _) -> pure tc
            Nothing -> fail "Raw11g: cannot extract Nat TyCon from thick2"
        [] -> fail "Raw11g: thick2 missing argument"
    optTc <- case splitTyConApp_maybe optRes of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract Opt TyCon from thick2"
    thick2EqId <- findTopId "thick2Eq" binds
    eqTyCon <- case splitTyConApp_maybe (peelResultTy (idType thick2EqId)) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract :~: TyCon"
    (_, sDc) <- twoDataCons "Nat" natTc
    noneDc <- firstDataCon "Opt" optTc
    let natTy = mkTyConApp natTc []
        noneTy = mkTyConApp (promoteDataCon noneDc) [natTy]
    [u1, u2, u3, u4] <- take 4 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'h'
    let cVar = mkSysLocal (fsLit "c") u1 manyDataConTy natTy
        nVar = mkSysLocal (fsLit "n") u2 manyDataConTy natTy
        lhsTy = mkTyConApp thick2Tc [mkTyConApp (promoteDataCon sDc) [R.TermVarTy cVar], mkTyConApp (promoteDataCon sDc) [R.TermVarTy nVar]]
        eqValTy a b = mkTyConApp eqTyCon [mkTyConApp optTc [natTy], a, b]
        wVar = mkSysLocal (fsLit "w") u3 manyDataConTy (eqValTy lhsTy lhsTy)
        forgedCo = mkForgedEq lhsTy noneTy
        badRhs =
            C.Lam cVar
                $ C.Lam nVar
                $ C.Lam wVar
                $ C.Cast (C.Var wVar) (R.SubCo (R.TyConAppCo R.Nominal eqTyCon [R.Refl (mkTyConApp optTc [natTy]), R.Refl lhsTy, forgedCo]))
        badTy =
            R.DepFunTy R.DepFunVisible cVar
                $ R.DepFunTy R.DepFunVisible nVar
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (eqValTy lhsTy lhsTy) (eqValTy lhsTy noneTy)
        bForged = C.NonRec (mkSysLocal (fsLit "forgedHelperStep") u4 manyDataConTy badTy) badRhs
    checkAllPass "helper-accept" cc ext binds ["thick2Eq", "lookupWrapNone", "diffPairSelf"]
    checkLastRejects "helper-forged" cc ext (binds ++ [bForged]) "forgedHelperStep" "no reduction for the axiom"

-- | Control 4: trTransCo / bridgeCastTy bridges TCast-vs-TCast and TFam middles, and rejects mismatched middles.
checkTransCastBridgeControls :: CompiledCore -> IO ()
checkTransCastBridgeControls cc = do
    -- 4b: TransCo across two distinct higher-kinded TCast proofs (TCast f s1 vs TCast f s2).
    [um, ue, uf, ug, ux, ub] <- take 6 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'c'
    let tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        m = tv um "m" matchabilityTy
        eqFlag = mkCoVar (mkSystemVarName ue (fsLit "flag")) (mkNomEqPred matchableDataConTy (mkTyVarTy m))
        kind flag = R.FunTy R.FTF_T_T flag manyDataConTy liftedTypeKind liftedTypeKind
        f = tv uf "f" (kind matchableDataConTy)
        g = tv ug "g" (kind matchableDataConTy)
        x = mkSysLocal (fsLit "x") ux manyDataConTy (mkAppTy (mkTyVarTy f) boolTy)
        vis = coreTyLamForAllTyFlag
        kco1 = R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.CoVarCo eqFlag) (R.Refl manyDataConTy) (R.Refl liftedTypeKind) (R.Refl liftedTypeKind)
        kco2 = R.FunCo R.Nominal R.FTF_T_T R.FTF_T_T (R.TransCo (R.Refl matchableDataConTy) (R.CoVarCo eqFlag)) (R.Refl manyDataConTy) (R.Refl liftedTypeKind) (R.Refl liftedTypeKind)
        scoped1 = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco1) (mkReflCo R.Representational matchabilityTy)
        scoped2 = R.ForAllCo g vis vis (R.Refl unmatchableDataConTy) (R.MCo kco2) (mkReflCo R.Representational matchabilityTy)
        headCo1 = R.GRefl R.Nominal (mkTyVarTy f) (R.MCo (R.SelCo (R.SelForAll R.SelKind) scoped1))
        headCo2 = R.GRefl R.Nominal (mkTyVarTy f) (R.MCo (R.SelCo (R.SelForAll R.SelKind) scoped2))
        transTCastCo = R.TransCo (R.AppCo headCo1 (R.Refl boolTy)) (R.SymCo (R.AppCo headCo2 (R.Refl boolTy)))
        tcastRhs = foldr C.Lam (C.Cast (C.Var x) (R.SubCo transTCastCo)) [m, eqFlag, f, x]
        tcastTy =
            R.ForAllTy unmatchableDataConTy (Bndr m vis)
                $ R.ForAllTy unmatchableDataConTy (Bndr eqFlag vis)
                $ R.ForAllTy unmatchableDataConTy (Bndr f vis)
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy (mkAppTy (mkTyVarTy f) boolTy) (mkAppTy (mkTyVarTy f) boolTy)
    case importBinds [C.NonRec (mkSysLocal (fsLit "transTCastBridge") ub manyDataConTy tcastTy) tcastRhs] of
        Right (Imported sig [Binding _ (Right ty) (Right expr) _]) -> case checkClosed sig expr of
            Just (Checked _ actual _) | actual == ty -> pure ()
            _ -> fail "Raw11g: kernel rejected transTCastBridge"
        Right (Imported _ [Binding _ (Left err) _ _]) -> fail ("Raw11g: transTCastBridge type skip: " ++ err)
        Right (Imported _ [Binding _ _ (Left err) _]) -> fail ("Raw11g: transTCastBridge expr skip: " ++ err)
        Left err -> fail ("Raw11g: transTCastBridge import failed: " ++ err)
        Right _ -> fail "Raw11g: unexpected transTCastBridge binding list"

    -- 4a and 4c: TransCo across TFam with casted argument (accept) and mismatched middle (reject).
    let binds = ccBinds cc
        ext = ccExtEnv cc
    castFamId <- findTopId "castFamStep" binds
    (famTc, keepTc, tagTc, natTc) <- extractFamTyCons (idType castFamId)
    (zDc, sDc) <- twoDataCons "Nat" natTc
    let natTy = mkTyConApp natTc []
        zTy = mkTyConApp (promoteDataCon zDc) []
        sZTy = mkTyConApp (promoteDataCon sDc) [zTy]
    [u1, u2, u3, u4, u5, u6, u7, u8] <- take 8 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'd'
    let n1 = mkSysLocal (fsLit "n1") u1 manyDataConTy natTy
        n2 = mkSysLocal (fsLit "n2") u2 manyDataConTy natTy
        coEq = mkCoVar (mkSystemVarName u3 (fsLit "eqN")) (mkNomEqPred (R.TermVarTy n1) (R.TermVarTy n2))
        tagN1 = mkTyConApp tagTc [R.TermVarTy n1]
        tVar = mkSysLocal (fsLit "t") u4 manyDataConTy tagN1
        tagCo1 = R.TyConAppCo R.Nominal tagTc [R.CoVarCo coEq]
        tagCo2 = R.TyConAppCo R.Nominal tagTc [R.TransCo (R.Refl (R.TermVarTy n1)) (R.CoVarCo coEq)]
        c1 =
            R.TyConAppCo
                R.Nominal
                famTc
                [R.TyConAppCo R.Nominal keepTc [R.CoVarCo coEq, R.GRefl R.Nominal (R.TermVarTy tVar) (R.MCo tagCo1)]]
        c2 =
            R.SymCo
                ( R.TyConAppCo
                    R.Nominal
                    famTc
                    [R.TyConAppCo R.Nominal keepTc [R.CoVarCo coEq, R.GRefl R.Nominal (R.TermVarTy tVar) (R.MCo tagCo2)]]
                )
        famStart = mkTyConApp famTc [mkTyConApp keepTc [R.TermVarTy n1, R.TermVarTy tVar]]
        vVar = mkSysLocal (fsLit "v") u5 manyDataConTy famStart
        famBridgeRhs =
            C.Lam n1
                $ C.Lam n2
                $ C.Lam coEq
                $ C.Lam tVar
                $ C.Lam vVar
                $ C.Cast (C.Var vVar) (R.SubCo (R.TransCo c1 c2))
        famBridgeTy =
            R.DepFunTy R.DepFunVisible n1
                $ R.DepFunTy R.DepFunVisible n2
                $ R.ForAllTy unmatchableDataConTy (Bndr coEq vis)
                $ R.DepFunTy R.DepFunVisible tVar
                $ R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy famStart famStart
        bFamBridge = C.NonRec (mkSysLocal (fsLit "transFamCastBridge") u6 manyDataConTy famBridgeTy) famBridgeRhs
        famZ = mkTyConApp famTc [mkTyConApp tagTc [zTy]]
        famSZ = mkTyConApp famTc [mkTyConApp tagTc [sZTy]]
        badMidCo = R.TransCo (R.Refl famZ) (R.Refl famSZ)
        wZ = mkSysLocal (fsLit "wz") u7 manyDataConTy famZ
        bBadMid =
            C.NonRec
                (mkSysLocal (fsLit "transBadMiddle") u8 manyDataConTy (R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy famZ famSZ))
                (C.Lam wZ (C.Cast (C.Var wZ) (R.SubCo badMidCo)))
    checkAllPass "fam-cast-bridge" cc ext (binds ++ [bFamBridge]) ["castFamStep", "absurdCallApart", "transFamCastBridge"]
    checkLastRejects "bad-trans-middle" cc ext (binds ++ [bBadMid]) "transBadMiddle" ""
  where
    extractFamTyCons :: R.Type -> IO (TyCon, TyCon, TyCon, TyCon)
    extractFamTyCons ty = case ty of
        R.DepFunTy _ nBndr (R.FunTy _ _ _ arg _) -> case (splitTyConApp_maybe (idType nBndr), arg) of
            (Just (natTc, _), R.DepFunTy _ xBndr res) -> case (splitTyConApp_maybe (idType xBndr), splitTyConApp_maybe res) of
                (Just (tagTc, _), Just (famTc, [keepApp])) -> case splitTyConApp_maybe keepApp of
                    Just (keepTc, _) -> pure (famTc, keepTc, tagTc, natTc)
                    Nothing -> fail "Raw11g: cannot extract Keep TyCon"
                _ -> fail "Raw11g: cannot extract Tag/FamKeep TyCon"
            _ -> fail "Raw11g: unexpected castFamStep binder shape"
        _ -> fail "Raw11g: unexpected castFamStep type"

-- | Control 5: global TermVarTy accepts source-table globals and fails closed on withheld/non-source-table globals.
checkGlobalTermVarControls :: CompiledCore -> IO ()
checkGlobalTermVarControls cc = do
    let binds = ccBinds cc
        ext0 = ccExtEnv cc
    incId <- findTopId "globalInc" binds
    mkHigherId <- findTopId "mkHigherInc" binds
    higherTc <- case splitTyConApp_maybe (idType mkHigherId) of
        Just (tc, _) -> pure tc
        Nothing -> fail "Raw11g: cannot extract Higher TyCon"
    incRhs <- case [rhs | C.NonRec v rhs <- binds, v == incId] of
        rhs : _ -> pure rhs
        [] -> fail "Raw11g: missing globalInc RHS"
    [uWith, uPlain, uB1, uB2, uB3, uX1, uX2, uX3] <- take 8 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 't'
    let modl = nameModule (idName incId)
        incUnf = mkSimpleUnfolding defaultUnfoldingOpts incRhs
        incExtId = setIdUnfolding incId incUnf
        nmWith = mkExternalName uWith modl (mkOccName varName "withheldGlobalFn") noSrcSpan
        withId = setIdUnfolding (setIdDetails (mkGlobalId WithheldBodyId nmWith (idType incId) vanillaIdInfo) WithheldBodyId) incUnf
        nmPlain = mkExternalName uPlain modl (mkOccName varName "plainGlobalFn") noSrcSpan
        plainId = setIdUnfolding (mkGlobalId VanillaId nmPlain (idType incId) vanillaIdInfo) incUnf
        mkIdBind u nm targetId ux =
            let ty = mkTyConApp higherTc [R.TermVarTy targetId]
                x = mkSysLocal (fsLit "x") ux manyDataConTy ty
             in C.NonRec (mkSysLocal (fsLit nm) u manyDataConTy (R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy ty ty)) (C.Lam x (C.Var x))
        bGlobalOk = mkIdBind uB1 "globalTermVarOk" incExtId uX1
        bGlobalWith = mkIdBind uB2 "globalTermVarWithheld" withId uX2
        bGlobalPlain = mkIdBind uB3 "globalTermVarPlain" plainId uX3
        extAll =
            ext0
                { extIds =
                    Map.insert (idName incExtId) incExtId
                        $ Map.insert (idName withId) withId
                        $ Map.insert (idName plainId) plainId (extIds ext0)
                }
    checkAllPass "global-local" cc ext0 binds ["useBeforeVal", "mkGlobalTag", "mkHigherInc"]
    checkAllPass "global-ext-ok" cc extAll [bGlobalOk] ["globalTermVarOk"]
    checkLastRejects "global-withheld" cc extAll [bGlobalWith] "globalTermVarWithheld" "withheld or uninterpreted function in a type"
    checkLastRejects "global-plain" cc extAll [bGlobalPlain] "globalTermVarPlain" "function without a source table in a type"

-- | Check one standalone synthetic Core binding against the kernel.
checkClosedPass :: String -> C.CoreBind -> IO ()
checkClosedPass label bind = case importBinds [bind] of
    Right (Imported sig [Binding _ (Right ty) (Right expr) _]) -> case checkClosed sig expr of
        Just (Checked _ actual _) | actual == ty -> pure ()
        _ -> fail ("Raw11g (" ++ label ++ "): kernel rejected binding")
    Right (Imported _ [Binding _ (Left err) _ _]) -> fail ("Raw11g (" ++ label ++ "): type skip: " ++ err)
    Right (Imported _ [Binding _ _ (Left err) _]) -> fail ("Raw11g (" ++ label ++ "): expr skip: " ++ err)
    Left err -> fail ("Raw11g (" ++ label ++ "): import failed: " ++ err)
    Right _ -> fail ("Raw11g (" ++ label ++ "): unexpected binding list")

-- | Require one standalone synthetic Core binding to be rejected with @needle@.
checkClosedReject :: String -> C.CoreBind -> String -> IO ()
checkClosedReject label bind needle = case importBinds [bind] of
    Left err -> checkNeedle err
    Right (Imported _ [Binding _ (Left err) _ _]) -> checkNeedle err
    Right (Imported _ [Binding _ _ (Left err) _]) -> checkNeedle err
    Right (Imported sig [Binding _ (Right ty) (Right expr) _]) -> case checkClosed sig expr of
        Just (Checked _ actual _) | actual == ty -> fail ("Raw11g (" ++ label ++ "): unexpectedly accepted")
        _ -> pure ()
    Right _ -> fail ("Raw11g (" ++ label ++ "): unexpected binding list")
  where
    checkNeedle err =
        unless (null needle || needle `isInfixOf` err) $
            fail ("Raw11g (" ++ label ++ "): unexpected error: " ++ err)

-- | Control 6: type lets and coercion lets (positive and rejecting negative controls).
checkTypeAndCoercionLetControls :: CompiledCore -> IO ()
checkTypeAndCoercionLetControls _ = do
    us <- take 30 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'L'
    let [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30] = us
        tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        vis = coreTyLamForAllTyFlag
        arr a b = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy a b
        -- Positive 1: let @t = Bool in (\x :: t -> x) :: Bool -> Bool
        tVar = tv u1 "t" liftedTypeKind
        xT = mkSysLocal (fsLit "x") u2 manyDataConTy (mkTyVarTy tVar)
        bTyLetOk =
            C.NonRec
                (mkSysLocal (fsLit "typeLetOk") u3 manyDataConTy (arr boolTy boolTy))
                (C.Let (C.NonRec tVar (C.Type boolTy)) (C.Lam xT (C.Var xT)))
        -- Positive 2: \(a b :: Type) (c :: a ~# b) (x :: a) -> let cv = c in x |> SubCo cv
        a1 = tv u4 "a" liftedTypeKind
        b1 = tv u5 "b" liftedTypeKind
        c1 = mkCoVar (mkSystemVarName u6 (fsLit "c")) (mkNomEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        cv1 = mkCoVar (mkSystemVarName u7 (fsLit "cv")) (mkNomEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        x1 = mkSysLocal (fsLit "x") u8 manyDataConTy (mkTyVarTy a1)
        bNomCoLetOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "nomCoLetOk")
                    u9
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ arr (mkTyVarTy a1) (mkTyVarTy b1)
                    )
                )
                ( foldr
                    C.Lam
                    (C.Let (C.NonRec cv1 (C.Coercion (R.CoVarCo c1))) (C.Cast (C.Var x1) (R.SubCo (R.CoVarCo cv1))))
                    [a1, b1, c1, x1]
                )
        -- Positive 3: representational coercion let
        c2 = mkCoVar (mkSystemVarName u10 (fsLit "cr")) (mkReprEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        cv2 = mkCoVar (mkSystemVarName u11 (fsLit "cvr")) (mkReprEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        x2 = mkSysLocal (fsLit "xr") u12 manyDataConTy (mkTyVarTy a1)
        bRepCoLetOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repCoLetOk")
                    u13
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c2 vis)
                        $ arr (mkTyVarTy a1) (mkTyVarTy b1)
                    )
                )
                ( foldr
                    C.Lam
                    (C.Let (C.NonRec cv2 (C.Coercion (R.CoVarCo c2))) (C.Cast (C.Var x2) (R.CoVarCo cv2)))
                    [a1, b1, c2, x2]
                )
        -- Negative 1: kind mismatch in type let ('True :: Bool /= Type)
        trueTy = mkTyConApp (promoteDataCon trueDataCon) []
        tBadKind = tv u14 "tk" liftedTypeKind
        bTyLetBadKind =
            C.NonRec
                (mkSysLocal (fsLit "typeLetBadKind") u15 manyDataConTy boolTy)
                (C.Let (C.NonRec tBadKind (C.Type trueTy)) (C.Var trueDataConId))
        -- Negative 2: unboxed kind in type let
        tUnbox = tv u16 "tu" (typeKind intPrimTy)
        bTyLetUnbox =
            C.NonRec
                (mkSysLocal (fsLit "typeLetUnboxed") u17 manyDataConTy boolTy)
                (C.Let (C.NonRec tUnbox (C.Type intPrimTy)) (C.Var trueDataConId))
        -- Negative 3: coercion let type mismatch
        cvBadTy = mkCoVar (mkSystemVarName u18 (fsLit "cvBad")) (mkNomEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        bCoLetBadTy =
            C.NonRec
                ( mkSysLocal
                    (fsLit "coLetBadTy")
                    u19
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a1 vis) $
                        R.ForAllTy unmatchableDataConTy (Bndr b1 vis) boolTy
                    )
                )
                (foldr C.Lam (C.Let (C.NonRec cvBadTy (C.Coercion (R.Refl (mkTyVarTy a1)))) (C.Var trueDataConId)) [a1, b1])
        -- Negative 4: phantom coercion RHS on a coercion let (role mismatch)
        cvPhant = mkCoVar (mkSystemVarName u20 (fsLit "cvP")) (mkNomEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        bCoLetPhant =
            C.NonRec
                ( mkSysLocal
                    (fsLit "coLetPhant")
                    u21
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a1 vis) $
                        R.ForAllTy unmatchableDataConTy (Bndr b1 vis) boolTy
                    )
                )
                ( foldr
                    C.Lam
                    ( C.Let
                        (C.NonRec cvPhant (C.Coercion (R.UnivCo R.PhantomProv R.Phantom (mkTyVarTy a1) (mkTyVarTy b1) R.NoUnivCoDeps)))
                        (C.Var trueDataConId)
                    )
                    [a1, b1]
                )
        -- Negative 5: recursive coercion let
        cvRec = mkCoVar (mkSystemVarName u22 (fsLit "cvRec")) (mkNomEqPred boolTy boolTy)
        bCoLetRec =
            C.NonRec
                (mkSysLocal (fsLit "coLetRec") u23 manyDataConTy boolTy)
                (C.Let (C.Rec [(cvRec, C.Coercion (R.CoVarCo cvRec))]) (C.Var trueDataConId))
        -- Negative 6: dead coercion let with forged coercion RHS
        cvDead = mkCoVar (mkSystemVarName u24 (fsLit "cvDead")) (mkNomEqPred (mkTyVarTy a1) (mkTyVarTy b1))
        bCoLetDeadForged =
            C.NonRec
                ( mkSysLocal
                    (fsLit "coLetDeadForged")
                    u25
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a1 vis) $
                        R.ForAllTy unmatchableDataConTy (Bndr b1 vis) boolTy
                    )
                )
                ( foldr
                    C.Lam
                    (C.Let (C.NonRec cvDead (C.Coercion (mkForgedEq (mkTyVarTy a1) (mkTyVarTy b1)))) (C.Var trueDataConId))
                    [a1, b1]
                )
        -- Negative 7: escaping coercion let binder in result type
        fEsc = tv u26 "fEsc" (R.ForAllTy unmatchableDataConTy (Bndr cv1 vis) liftedTypeKind)
        xEsc = mkSysLocal (fsLit "xEsc") u27 manyDataConTy (mkAppTy (mkTyVarTy fEsc) (R.CoercionTy (R.CoVarCo cv1)))
        bCoLetEscape =
            C.NonRec
                ( mkSysLocal
                    (fsLit "coLetEscape")
                    u28
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr fEsc vis)
                        $ arr (mkAppTy (mkTyVarTy fEsc) (R.CoercionTy (R.CoVarCo c1))) (mkAppTy (mkTyVarTy fEsc) (R.CoercionTy (R.CoVarCo c1)))
                    )
                )
                ( foldr
                    C.Lam
                    (C.Let (C.NonRec cv1 (C.Coercion (R.CoVarCo c1))) (C.Var xEsc))
                    [a1, b1, c1, fEsc]
                )
        -- Silence unused unique bindings cleanly via one extra negative: non-type RHS on type let
        tNonTy = tv u29 "tNonTy" liftedTypeKind
        bTyLetNonTy =
            C.NonRec
                (mkSysLocal (fsLit "typeLetNonTy") u30 manyDataConTy boolTy)
                (C.Let (C.NonRec tNonTy (C.Var trueDataConId)) (C.Var trueDataConId))
    checkClosedPass "type-let-ok" bTyLetOk
    checkClosedPass "nom-co-let-ok" bNomCoLetOk
    checkClosedPass "rep-co-let-ok" bRepCoLetOk
    checkClosedReject "type-let-bad-kind" bTyLetBadKind "type let kind mismatch"
    checkClosedReject "type-let-unboxed" bTyLetUnbox "unboxed type let is not supported"
    checkClosedReject "type-let-non-type-rhs" bTyLetNonTy "type let requires a type right-hand side"
    checkClosedReject "co-let-bad-type" bCoLetBadTy "coercion let type or role mismatch"
    checkClosedReject "co-let-phantom" bCoLetPhant "coercion let type or role mismatch"
    checkClosedReject "co-let-rec" bCoLetRec "recursive type or coercion let is not supported"
    checkClosedReject "co-let-dead-forged" bCoLetDeadForged "no reduction for the axiom"
    checkClosedReject "co-let-escape" bCoLetEscape "coercion let binder escapes result type"

-- | Control 7: non-reflexive representational InstCo (homogeneous and heterogeneous value-kind).
checkRepInstCoControls :: CompiledCore -> IO ()
checkRepInstCoControls _ = do
    us <- take 22 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'i'
    let [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22] = us
        tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        vis = coreTyLamForAllTyFlag
        arr a b = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy a b
        a = tv u1 "a" liftedTypeKind
        b = tv u2 "b" liftedTypeKind
        c = mkCoVar (mkSystemVarName u3 (fsLit "c")) (mkNomEqPred (mkTyVarTy a) (mkTyVarTy b))
        xTv = tv u4 "x" liftedTypeKind
        polyTy = R.ForAllTy unmatchableDataConTy (Bndr xTv vis) (arr (mkTyVarTy xTv) (mkTyVarTy xTv))
        rHom = mkCoVar (mkSystemVarName u5 (fsLit "rHom")) (mkReprEqPred polyTy polyTy)
        fArg = mkSysLocal (fsLit "f") u6 manyDataConTy (arr (mkTyVarTy a) (mkTyVarTy a))
        -- Homogeneous non-reflexive representational InstCo: rHom @ c :: (a -> a) ~R# (b -> b)
        bHomOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repInstHomOk")
                    u7
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr rHom vis)
                        $ arr (arr (mkTyVarTy a) (mkTyVarTy a)) (arr (mkTyVarTy b) (mkTyVarTy b))
                    )
                )
                (foldr C.Lam (C.Cast (C.Var fArg) (R.InstCo (R.CoVarCo rHom) (R.CoVarCo c))) [a, b, c, rHom, fArg])
        -- Heterogeneous value-kind non-reflexive representational InstCo via GRefl + RCoInstK
        uA = tv u8 "uA" (mkTyVarTy a)
        vB = tv u9 "vB" (mkTyVarTy b)
        polyA = R.ForAllTy unmatchableDataConTy (Bndr uA vis) boolTy
        polyB = R.ForAllTy unmatchableDataConTy (Bndr vB vis) boolTy
        rHet = mkCoVar (mkSystemVarName u10 (fsLit "rHet")) (mkReprEqPred polyA polyB)
        xVal = tv u11 "xVal" (mkTyVarTy a)
        wVal = mkSysLocal (fsLit "wVal") u12 manyDataConTy boolTy
        cHetArg = R.GRefl R.Nominal (mkTyVarTy xVal) (R.MCo (R.CoVarCo c))
        bHetOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repInstHetValOk")
                    u13
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr xVal vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr rHet vis)
                        $ arr boolTy boolTy
                    )
                )
                (foldr C.Lam (C.Cast (C.Var wVal) (R.InstCo (R.CoVarCo rHet) cHetArg)) [a, b, c, xVal, rHet, wVal])
        -- Negative 1: non-nominal argument coercion to representational InstCo
        bNonNom =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repInstNonNom")
                    u14
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr rHom vis)
                        $ arr (arr (mkTyVarTy a) (mkTyVarTy a)) (arr (mkTyVarTy b) (mkTyVarTy b))
                    )
                )
                (foldr C.Lam (C.Cast (C.Var fArg) (R.InstCo (R.CoVarCo rHom) (R.SubCo (R.CoVarCo c)))) [a, b, c, rHom, fArg])
        -- Negative 2: forged nominal argument coercion
        fArg2 = mkSysLocal (fsLit "f2") u15 manyDataConTy (arr (mkTyVarTy a) (mkTyVarTy a))
        bForged =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repInstForged")
                    u16
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr rHom vis)
                        $ arr (arr (mkTyVarTy a) (mkTyVarTy a)) (arr (mkTyVarTy b) (mkTyVarTy b))
                    )
                )
                (foldr C.Lam (C.Cast (C.Var fArg2) (R.InstCo (R.CoVarCo rHom) (mkForgedEq (mkTyVarTy a) (mkTyVarTy b)))) [a, b, rHom, fArg2])
        _ = (u17, u18, u19, u20, u21, u22)
    checkClosedPass "rep-inst-hom-ok" bHomOk
    checkClosedPass "rep-inst-het-val-ok" bHetOk
    checkClosedReject "rep-inst-non-nom-arg" bNonNom "unsupported representational coercion"
    checkClosedReject "rep-inst-forged-arg" bForged "no reduction for the axiom"

-- | Control 8: representational AppCo over CoercionTy (positive and rejecting controls).
checkCoercionTyAppControls :: CompiledCore -> IO ()
checkCoercionTyAppControls _ = do
    us <- take 16 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 's'
    let [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16] = us
        tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        vis = coreTyLamForAllTyFlag
        arr a b = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy a b
        a = tv u1 "a" liftedTypeKind
        b = tv u2 "b" liftedTypeKind
        c1 = mkCoVar (mkSystemVarName u3 (fsLit "c1")) (mkNomEqPred (mkTyVarTy a) (mkTyVarTy b))
        c2 = mkCoVar (mkSystemVarName u4 (fsLit "c2")) (mkNomEqPred (mkTyVarTy a) (mkTyVarTy b))
        cvKind = mkCoVar (mkSystemVarName u5 (fsLit "cvk")) (mkNomEqPred (mkTyVarTy a) (mkTyVarTy b))
        fKind = R.ForAllTy unmatchableDataConTy (Bndr cvKind vis) liftedTypeKind
        f = tv u6 "f" fKind
        g = tv u7 "g" fKind
        fC1 = mkAppTy (mkTyVarTy f) (R.CoercionTy (R.CoVarCo c1))
        fC2 = mkAppTy (mkTyVarTy f) (R.CoercionTy (R.CoVarCo c2))
        gC2 = mkAppTy (mkTyVarTy g) (R.CoercionTy (R.CoVarCo c2))
        x = mkSysLocal (fsLit "x") u8 manyDataConTy fC1
        irrelCo = R.UnivCo R.ProofIrrelProv R.Nominal (R.CoercionTy (R.CoVarCo c1)) (R.CoercionTy (R.CoVarCo c2)) R.NoUnivCoDeps
        -- Positive: representational AppCo with reflexive head over ProofIrrelProv CoercionTy
        bOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repAppCoCoercionTyOk")
                    u9
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c2 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr f vis)
                        $ arr fC1 fC2
                    )
                )
                ( foldr
                    C.Lam
                    (C.Cast (C.Var x) (R.AppCo (R.GRefl R.Representational (mkTyVarTy f) R.MRefl) irrelCo))
                    [a, b, c1, c2, f, x]
                )
        -- Negative 1: higher-kinded representational CoVar head coercion (rejected fail-closed)
        rFG = mkCoVar (mkSystemVarName u10 (fsLit "rFG")) (mkReprEqPred (mkTyVarTy f) (mkTyVarTy g))
        bNonNomHead =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repAppCoNonNomHead")
                    u11
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c2 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr f vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr g vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr rFG vis)
                        $ arr fC1 gC2
                    )
                )
                (foldr C.Lam (C.Cast (C.Var x) (R.AppCo (R.CoVarCo rFG) irrelCo)) [a, b, c1, c2, f, g, rFG, x])
        -- Negative 2: forged inner coercion inside CoercionTy argument
        forgedArg = R.UnivCo R.ProofIrrelProv R.Nominal (R.CoercionTy (R.CoVarCo c1)) (R.CoercionTy (mkForgedEq (mkTyVarTy a) (mkTyVarTy b))) R.NoUnivCoDeps
        bBadInner =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repAppCoBadInner")
                    u12
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr f vis)
                        $ arr fC1 (mkAppTy (mkTyVarTy f) (R.CoercionTy (mkForgedEq (mkTyVarTy a) (mkTyVarTy b))))
                    )
                )
                ( foldr
                    C.Lam
                    (C.Cast (C.Var x) (R.AppCo (R.GRefl R.Representational (mkTyVarTy f) R.MRefl) forgedArg))
                    [a, b, c1, f, x]
                )
        -- Negative 3: non-nominal (SubCo) argument coercion over CoercionTy
        bNonNomArg =
            C.NonRec
                ( mkSysLocal
                    (fsLit "repAppCoNonNomArg")
                    u13
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c2 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr f vis)
                        $ arr fC1 fC2
                    )
                )
                ( foldr
                    C.Lam
                    (C.Cast (C.Var x) (R.AppCo (R.GRefl R.Representational (mkTyVarTy f) R.MRefl) (R.SubCo irrelCo)))
                    [a, b, c1, c2, f, x]
                )
        _ = (u14, u15, u16)
    checkClosedPass "rep-appco-coercionty-ok" bOk
    checkClosedReject "rep-appco-non-nom-head" bNonNomHead "value type requires a lifted representation"
    checkClosedReject "rep-appco-bad-inner" bBadInner "no reduction for the axiom"
    checkClosedReject "rep-appco-non-nom-arg" bNonNomArg "unsupported representational coercion"

-- | Control 9a: promoted constructor coercion with a changing KType argument and dependent KTy field.
checkPromotedNonValueControls :: CompiledCore -> IO ()
checkPromotedNonValueControls _ = do
    us <- take 12 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'p'
    let [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12] = us
        tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        vis = coreTyLamForAllTyFlag
        arr a b = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy a b
        a = tv u1 "a" liftedTypeKind
        b = tv u2 "b" liftedTypeKind
        c = mkCoVar (mkSystemVarName u3 (fsLit "c")) (mkNomEqPred (mkTyVarTy a) (mkTyVarTy b))
        x = mkSysLocal (fsLit "x") u4 manyDataConTy (mkTyVarTy a)
        pairTc = tupleTyCon Boxed 2
        pairProm = promoteDataCon (tupleDataCon Boxed 2)
        trueTy = mkTyConApp (promoteDataCon trueDataCon) []
        pairL = mkTyConApp pairProm [mkTyVarTy a, boolTy, R.TermVarTy x, trueTy]
        xCast = R.CastTy (R.TermVarTy x) (R.CoVarCo c)
        pairR = mkTyConApp pairProm [mkTyVarTy b, boolTy, xCast, trueTy]
        f = tv u5 "f" (R.FunTy R.FTF_T_T matchableDataConTy manyDataConTy (mkTyConApp pairTc [mkTyVarTy a, boolTy]) liftedTypeKind)
        -- Wait: pairL has kind (a, Bool) and pairR has kind (b, Bool); observe via polymorphic P :: forall k. k -> Type
        kTv = tv u6 "k" liftedTypeKind
        uTv = tv u7 "u" (mkTyVarTy kTv)
        pObs =
            tv
                u8
                "p"
                ( R.ForAllTy matchableDataConTy (Bndr kTv vis) $
                    R.FunTy R.FTF_T_T matchableDataConTy manyDataConTy (mkTyVarTy kTv) liftedTypeKind
                )
        obsL = mkAppTy (mkAppTy (mkTyVarTy pObs) (mkTyConApp pairTc [mkTyVarTy a, boolTy])) pairL
        obsR = mkAppTy (mkAppTy (mkTyVarTy pObs) (mkTyConApp pairTc [mkTyVarTy b, boolTy])) pairR
        w = mkSysLocal (fsLit "w") u9 manyDataConTy obsL
        pairKindCo = R.TyConAppCo R.Nominal pairTc [R.CoVarCo c, R.Refl boolTy]
        pairValCo =
            R.TyConAppCo
                R.Nominal
                pairProm
                [R.CoVarCo c, R.Refl boolTy, R.GRefl R.Nominal (R.TermVarTy x) (R.MCo (R.CoVarCo c)), R.Refl trueTy]
        fullCo = R.AppCo (R.AppCo (R.Refl (mkTyVarTy pObs)) pairKindCo) pairValCo
        bOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "promotedNonValueCoOk")
                    u10
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c vis)
                        $ R.DepFunTy R.DepFunVisible x
                        $ R.ForAllTy unmatchableDataConTy (Bndr pObs vis)
                        $ arr obsL obsR
                    )
                )
                (foldr C.Lam (C.Cast (C.Var w) (R.SubCo fullCo)) [a, b, c, x, pObs, w])
        badPairCo =
            R.TyConAppCo
                R.Nominal
                pairProm
                [R.SubCo (R.CoVarCo c), R.Refl boolTy, R.GRefl R.Nominal (R.TermVarTy x) (R.MCo (R.CoVarCo c)), R.Refl trueTy]
        badCo = R.AppCo (R.AppCo (R.Refl (mkTyVarTy pObs)) pairKindCo) badPairCo
        bBad =
            C.NonRec
                ( mkSysLocal
                    (fsLit "promotedNonValueBadRole")
                    u11
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr a vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr b vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c vis)
                        $ R.DepFunTy R.DepFunVisible x
                        $ R.ForAllTy unmatchableDataConTy (Bndr pObs vis)
                        $ arr obsL obsR
                    )
                )
                (foldr C.Lam (C.Cast (C.Var w) (R.SubCo badCo)) [a, b, c, x, pObs, w])
        _ = (f, uTv, u12)
    checkClosedPass "promoted-nonvalue-co-ok" bOk
    checkClosedReject "promoted-nonvalue-bad-role" bBad "non-nominal argument in promoted constructor coercion"

{- | Control 9b: retained-field promoted constructor ('MkRetBox') at -O0/-O2
and non-reflexive built-in rules ('ScopedLambdaClosure' and 'FromNaturalNum').
-}
checkBuiltinAndRetainedControls :: FilePath -> FilePath -> IO ()
checkBuiltinAndRetainedControls libdir outDir = do
    let srcDir = outDir </> "raw11g-builtin"
        srcFile = srcDir </> "Raw11gBuiltin.hs"
        outO0 = srcDir </> "o0"
        outO2 = srcDir </> "o2"
    createDirectoryIfMissing True outO0
    createDirectoryIfMissing True outO2
    writeFile srcFile $
        unlines
            [ "{-# LANGUAGE DataKinds #-}"
            , "{-# LANGUAGE DependentTypes #-}"
            , "{-# LANGUAGE GADTs #-}"
            , "{-# LANGUAGE KindSignatures #-}"
            , "{-# LANGUAGE TypeFamilies #-}"
            , "{-# LANGUAGE TypeOperators #-}"
            , "module Raw11gBuiltin (Nat (..), RetBox (..), IdRet, mkRetId, lam1, lam2) where"
            , "import Data.Proxy (Proxy (..))"
            , "import Data.Type.Equality ((:~:) (Refl))"
            , "import GHC.Matchability (U)"
            , "data Nat = Z | S Nat"
            , "data RetBox (n :: Nat) where"
            , "  MkRetBox :: foreach (n :: Nat) -> RetBox n"
            , "type family IdRet (n :: Nat) :: RetBox n where"
            , "  IdRet n = 'MkRetBox n"
            , "mkRetId :: foreach (n :: Nat) -> IdRet n :~: 'MkRetBox n"
            , "mkRetId _ = Refl"
            , "lam1 :: Proxy ((\\(x :: Nat) -> x) :: Nat %U -> Nat)"
            , "lam1 = Proxy"
            , "lam2 :: Proxy ((\\(y :: Nat) -> y) :: Nat %U -> Nat)"
            , "lam2 = Proxy"
            ]
    cc0 <- compileToDependentCore [] libdir outO0 0 srcFile
    cc2 <- compileToDependentCore [] libdir outO2 2 srcFile
    checkAllPass "retained-promoted-O0" cc0 (ccExtEnv cc0) (ccBinds cc0) ["mkRetId", "lam1", "lam2"]
    checkAllPass "retained-promoted-O2" cc2 (ccExtEnv cc2) (ccBinds cc2) ["mkRetId", "lam1", "lam2"]
    -- Extract the two alpha-equivalent generated $lambda: TyCons from lam1 / lam2
    lam1Id <- findTopId "lam1" (ccBinds cc0)
    lam2Id <- findTopId "lam2" (ccBinds cc0)
    (proxyTc, lam1Ty) <- case splitTyConApp_maybe (idType lam1Id) of
        Just (tc, [_, arg]) -> pure (tc, arg)
        _ -> fail "Raw11g: unexpected lam1 type"
    lam2Ty <- case splitTyConApp_maybe (idType lam2Id) of
        Just (_, [_, arg]) -> pure arg
        _ -> fail "Raw11g: unexpected lam2 type"
    scopedRule <- case lookupUFM builtInCoAxiomRules (fsLit "ScopedLambdaClosure") of
        Just r -> pure r
        Nothing -> fail "Raw11g: missing ScopedLambdaClosure rule"
    fromNatRule <- case lookupUFM builtInCoAxiomRules fromNaturalNumName of
        Just r -> pure r
        Nothing -> fail "Raw11g: missing FromNaturalNum rule"
    us <- take 12 . uniqsFromSupply <$> mkSplitUniqSupplyGrimily 'b'
    let [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12] = us
        tv u n = mkTyVar (mkSystemName u (mkTyVarOcc n))
        vis = coreTyLamForAllTyFlag
        arr a b = R.FunTy R.FTF_T_T unmatchableDataConTy manyDataConTy a b
        lamKind = typeKind lam1Ty
        fEnd = tv u1 "fEnd" lamKind
        c1 = mkCoVar (mkSystemVarName u2 (fsLit "c1")) (mkNomEqPred lam1Ty (mkTyVarTy fEnd))
        c2 = mkCoVar (mkSystemVarName u3 (fsLit "c2")) (mkNomEqPred lam2Ty (mkTyVarTy fEnd))
        p1 = mkTyConApp proxyTc [lamKind, lam1Ty]
        pEnd = mkTyConApp proxyTc [lamKind, mkTyVarTy fEnd]
        x = mkSysLocal (fsLit "x") u4 manyDataConTy p1
        -- Positive: ScopedLambdaClosure with BOTH premises non-reflexive ([CoVarCo c1, CoVarCo c2])
        coNonRefl = R.AxiomCo scopedRule [R.CoVarCo c1, R.CoVarCo c2]
        bBuiltinOk =
            C.NonRec
                ( mkSysLocal
                    (fsLit "builtinNonReflScopedOk")
                    u5
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr fEnd vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c1 vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c2 vis)
                        $ arr p1 pEnd
                    )
                )
                ( foldr
                    C.Lam
                    (C.Cast (C.Var x) (R.SubCo (R.TyConAppCo R.Nominal proxyTc [R.Refl lamKind, coNonRefl])))
                    [fEnd, c1, c2, x]
                )
        -- Negative 1: forged premise 1 (must be rejected even though proves ignores c1's RHS)
        coBadC1 = R.AxiomCo scopedRule [mkForgedEq lam1Ty (mkTyVarTy fEnd), R.CoVarCo c2]
        bBadC1 =
            C.NonRec
                ( mkSysLocal
                    (fsLit "builtinBadC1")
                    u6
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr fEnd vis)
                        $ R.ForAllTy unmatchableDataConTy (Bndr c2 vis)
                        $ arr p1 pEnd
                    )
                )
                ( foldr
                    C.Lam
                    (C.Cast (C.Var x) (R.SubCo (R.TyConAppCo R.Nominal proxyTc [R.Refl lamKind, coBadC1])))
                    [fEnd, c2, x]
                )
        -- Negative 2: forged premise 2
        coBadC2 = R.AxiomCo scopedRule [R.Refl lam1Ty, mkForgedEq lam2Ty (mkTyVarTy fEnd)]
        bBadC2 =
            C.NonRec
                ( mkSysLocal
                    (fsLit "builtinBadC2")
                    u7
                    manyDataConTy
                    ( R.ForAllTy unmatchableDataConTy (Bndr fEnd vis) $
                        arr p1 pEnd
                    )
                )
                ( foldr
                    C.Lam
                    (C.Cast (C.Var x) (R.SubCo (R.TyConAppCo R.Nominal proxyTc [R.Refl lamKind, coBadC2])))
                    [fEnd, x]
                )
        -- Negative 3: forged rule claiming FromNaturalNum name with invalid endpoints
        forgedFromNatRule = BuiltInRule fromNaturalNumName R.Nominal [R.Nominal, R.Nominal] (\_ -> Just (Pair boolTy boolTy))
        yBool = mkSysLocal (fsLit "yb") u8 manyDataConTy boolTy
        bBadFromNat =
            C.NonRec
                (mkSysLocal (fsLit "builtinBadFromNat") u9 manyDataConTy (arr boolTy boolTy))
                (C.Lam yBool (C.Cast (C.Var yBool) (R.SubCo (R.AxiomCo forgedFromNatRule [R.Refl boolTy, R.Refl boolTy]))))
        _ = (fromNatRule, u10, u11, u12)
    checkAllPass "builtin-nonrefl-scoped-ok" cc0 (ccExtEnv cc0) (ccBinds cc0 ++ [bBuiltinOk]) ["builtinNonReflScopedOk"]
    checkLastRejects "builtin-bad-c1" cc0 (ccExtEnv cc0) (ccBinds cc0 ++ [bBadC1]) "builtinBadC1" "no reduction for the axiom"
    checkLastRejects "builtin-bad-c2" cc0 (ccExtEnv cc0) (ccBinds cc0 ++ [bBadC2]) "builtinBadC2" "no reduction for the axiom"
    checkLastRejects "builtin-bad-fromnat" cc0 (ccExtEnv cc0) (ccBinds cc0 ++ [bBadFromNat]) "builtinBadFromNat" "invalid built-in rule coercion"

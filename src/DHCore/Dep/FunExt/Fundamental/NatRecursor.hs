{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

-- | Structural induction on the telescope and numeral for the two Nat recursors.
module DHCore.Dep.FunExt.Fundamental.NatRecursor (
    actTyThinConsInstCo,
    actTyThinConsInstTm,
    actUThinWkErase,
    addNatSuccR,
    addNatZeroR,
    fixNatLoop,
    fixNatRLoop,
    lbkStatus,
    mkCPModeFromLBK,
    mkCPModeFromTBK,
    rdepModeOfGround,
    semRelStrengthenWk,
    tbkStatus,
    telCtxAppend,
) where

import DHCore.Arith (LE (..))
import DHCore.Dep.AppendixC.Scoping (ScopedU (..))
import DHCore.Dep.Context (Is (..))
import DHCore.Dep.Erase (eraseE (..), eraseSubstE, eraseTy (..))
import DHCore.Dep.FunExt.ClosedErase (
    CloseItem (..),
    ClosedU,
    coerCtxClosedTy,
    eraseCloseSub (..),
    parNomStarAppLeft,
 )
import DHCore.Dep.FunExt.FixUnfold (eraseUnfoldNatFixN, eraseUnfoldNatFixR)
import DHCore.Dep.FunExt.Fundamental.Closure (
    CPModeOk (..),
    CastTrickRes (..),
    FundTermRes (..),
    JoinAtMask (..),
    SameLenClose (..),
    SameLenU (..),
    actEntryThinTerm,
    actTyThinArrLifted,
    actTyThinConsShiftLocal,
    actTyThinInstTm,
    actTyThinLookupNat,
    actTyThinMatchFlag,
    actTyThinProNil,
    actTyThinProOne,
    actTyThinShiftIhTy,
    actTyThinShiftN,
    actUThinApp,
    actUThinCase,
    actUThinCaseR,
    actUThinConsShift,
    actUThinFix,
    actUThinLam,
    actUThinLookupClosed,
    actUThinShiftUN,
    actUThinShiftVarZero,
    actUThinSubstZero,
    actUsThin (..),
    appendClose (..),
    appendCloseAssoc,
    appendModeCtx (..),
    appendUs (..),
    castTrick2,
    closeSubKindType,
    coerWkKindType,
    cpModeToJoinMask,
    cpModeWk,
    eraseCloseSubAppend,
    eraseShiftEN,
    groundDeclIdxIs,
    isSizeTyActThin,
    lamsLenTelLift,
    lemmaKMasked,
    liftThinNConsTop,
    natValueClosed,
    parNomStarBeta,
    parNomStarCaseNullary,
    parNomStarCaseRNullary,
    parNomStarCaseRUnary,
    parNomStarCaseUnary,
    parNomStarUnroll,
    sameLenCloseErase,
    sameLenCloseShift,
    sameLenCloseSnoc,
    semRelExpandBoth,
    semRelNotSize,
    shiftCloseSubThinAppend,
    shiftEThinNatValue,
    shiftUThinClosed,
    symEqLocal,
    tyEqNotSize,
 )
import DHCore.Dep.FunExt.GroundArrow (GroundDecl (..), GroundSettlement (..), GroundValue (..))
import DHCore.Dep.FunExt.Nat (natValue (..))
import DHCore.Dep.FunExt.Overlay (
    FCoHas (..),
    FHasKind (..),
    FTelKinds (..),
    LetBinderKind (..),
    ModeCtx,
    TermBinderKind (..),
    VarStatus (..),
    coerModeCtx (..),
    fCoHasToCoHas,
    fHasKindToHasKind,
    letGroundStatus (..),
    letOtherStatus (..),
    modeOfGround (..),
    rdepAllowInTy (..),
    rdepLetOther,
 )
import DHCore.Dep.FunExt.SemRel (
    ClosingPair (..),
    EntryRel (..),
    ReachesLam (..),
    SemRel (..),
    SemRelArr (..),
    SemRelGround (..),
    UBulletU,
    WorldWk (..),
    closingPairLeft,
    closingPairRight,
    closingPairWk,
    closingPairWorld,
    groundValueInWorld,
    semRelStrengthenWkAt,
    semRelWk,
    worldWkComp,
    worldWkTarget,
    worldWkToCoerWk,
 )
import DHCore.Dep.FunExt.TyEq (
    ClosedKind (..),
    ClosedTy (..),
    FunExtWorld (..),
    TyEq (..),
    TyShape (..),
    closedKindActThin,
    groundValueInCoer,
    tyEqRefl,
    tyEqWk,
    tyShape (..),
    tyShapeShiftThin,
    worldCoerCtx,
 )
import DHCore.Dep.FunExt.World (
    CloseHit (..),
    CloseSub (..),
    Thin,
    actCoThin (..),
    actEThin (..),
    actEThinWk,
    actEntryThinCoer,
    actEntryThinRet,
    actTyThin (..),
    actTyThinCon,
    actTyThinPi,
    actTyThinWk,
    actUThin (..),
    appendCtx (..),
    appendThin (..),
    closeSubCo,
    closeSubKind,
    closeSubTy,
    coerWkTy,
    eraseActEThin,
    eraseShiftEThin,
    eraseShiftEThinClosed,
    isSizeTy (..),
    liftThin (..),
    liftThinN (..),
    liftThinNSucc,
    liftThinNZero,
    shiftCloseItemThin (..),
    shiftCloseSubThin (..),
    shiftEThin (..),
    shiftEThinAppend,
    shiftRArgThin (..),
    shiftRArgThinAppend,
    shiftTyThin (..),
    shiftTyThinAppend,
    shiftTyThinInstTm,
    shiftUThin (..),
    toIrrelCloseSub,
 )
import DHCore.Dep.Logical.FixNatSyntax (
    LamB (..),
    NatDecl,
    RetIhTy,
    RetSuccCtx,
    RetZeroCtx,
    arrsTy (..),
    lamsE (..),
    lamsLen (..),
    natCaseN (..),
    natCaseR (..),
    natFixN (..),
    natFixR (..),
    shiftIhTy (..),
    shiftLamBs (..),
    telCtx (..),
    telLift (..),
 )
import DHCore.Dep.Meta (reflectKind)
import DHCore.Dep.Par (
    ParNom (..),
    ParNomStar,
    ParsNom (..),
    joinNomRefl,
    parNomTarget,
    parNomTargets,
    shiftOrdered,
 )
import DHCore.Dep.Prim (PrimLit (LInt))
import DHCore.Dep.PrimCase (branchAt (..), findLit (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Sig (Lookup (..), Sig)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KType,
    KVal,
    MatchFlag (..),
    RArg (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    addNat (..),
    instCo (..),
    instTm (..),
    reflect (..),
    shiftEN (..),
    shiftTy (..),
    shiftTyN (..),
    substCo (..),
    substE (..),
    substTy (..),
    termRepl (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (Entry (..), HasKind (..), HasType, HasTypeM (..), liftedResult)
import DHCore.Dep.Untyped (
    U (..),
    nthU (..),
    shiftApplyU,
    shiftInstU,
    shiftNthU,
    shiftOpenU,
    shiftParamsU,
    shiftU (..),
    shiftUs (..),
    substU (..),
 )
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | World strengthening on packaged 'SemRel'.
semRelStrengthenWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    SemRel sig w' (shiftTyThin th t) u1 u2 ->
    SemRel sig w t u1 u2
semRelStrengthenWk sig w w' th t u1 u2 fw ww (MkSemRel sh eqSh sr) =
    case tyShapeShiftThin th t of
        Refl -> MkSemRel sh eqSh (semRelStrengthenWkAt sig sh w w' th t u1 u2 fw ww sr)

-- | Local shift-distribution lemma for 'branchAt'.
shiftBranchAtLocal ::
    foreach (c :: Nat) (i :: Maybe Nat) (as :: List U) (def :: U) ->
    shiftU c (branchAt i as def) :~: branchAt i (shiftUs c as) (shiftU c def)
shiftBranchAtLocal _ Nothing _ _ = Refl
shiftBranchAtLocal _ (Just _) [] _ = Refl
shiftBranchAtLocal _ (Just Zero) (_ : _) _ = Refl
shiftBranchAtLocal c (Just (Succ i)) (_ : as) def = shiftBranchAtLocal c (Just i) as def

-- | Local shifting preservation for 'ParNom'.
parNomShiftLocal :: foreach (c :: Nat) (a :: U) -> ParNom sig a b -> ParNom sig (shiftU c a) (shiftU c b)
parNomShiftLocal c a p = case p of
    PNVisibility -> case a of
        UVisibility _ -> PNVisibility
    PNLit -> case a of
        ULit _ -> PNLit
    PNVar -> case a of
        UVar _ -> PNVar
    PNLam pb -> case a of
        ULam b -> PNLam (parNomShiftLocal (Succ c) b pb)
    PNApp pf pa -> case a of
        UApp f x -> PNApp (parNomShiftLocal c f pf) (parNomShiftLocal c x pa)
    PNPack pf pa -> case a of
        UPack f x -> PNPack (parNomShiftLocal c f pf) (parNomShiftLocal c x pa)
    PNOpen pp pb -> case a of
        UOpen pkg b -> PNOpen (parNomShiftLocal c pkg pp) (parNomShiftLocal (Succ (Succ c)) b pb)
    PNUnpack pw px pb -> case a of
        UOpen (UPack w x) b -> case parNomTarget w pw of
            Is w2 -> case parNomTarget x px of
                Is x2 -> case parNomTarget b pb of
                    Is b2 -> case shiftOpenU c w2 x2 b2 of
                        Refl -> PNUnpack (parNomShiftLocal c w pw) (parNomShiftLocal c x px) (parNomShiftLocal (Succ (Succ c)) b pb)
    PNCon ps -> case a of
        UCon _ _ as -> PNCon (parNomShiftsLocal c as ps)
    PNNode ps -> case a of
        UNode _ _ as -> PNNode (parNomShiftsLocal c as ps)
    PNTyApp pf pa -> case a of
        UTyApp f x -> PNTyApp (parNomShiftLocal c f pf) (parNomShiftLocal c x pa)
    PNBind pb -> case a of
        UBind b -> PNBind (parNomShiftLocal (Succ c) b pb)
    PNNom pu -> case a of
        UNom u -> PNNom (parNomShiftLocal c u pu)
    PNCase ps palts -> case a of
        UCase s alts -> PNCase (parNomShiftLocal c s ps) (parNomShiftsLocal c alts palts)
    PNIntAdd pa pb -> case a of
        UIntAdd _ l r -> PNIntAdd (parNomShiftLocal c l pa) (parNomShiftLocal c r pb)
    PNIntAddValues -> case a of
        UIntAdd _ (ULit (LInt _)) (ULit (LInt _)) -> PNIntAddValues
    PNPrimOp1 pa -> case a of
        UPrimOp1 _ _ x -> PNPrimOp1 (parNomShiftLocal c x pa)
    PNPrimOp1Val eq -> case a of
        UPrimOp1 _ _ (ULit _) -> PNPrimOp1Val eq
    PNPrimOp2 pa pb -> case a of
        UPrimOp2 _ _ l r -> PNPrimOp2 (parNomShiftLocal c l pa) (parNomShiftLocal c r pb)
    PNPrimOp2Val eq -> case a of
        UPrimOp2 _ _ (ULit _) (ULit _) -> PNPrimOp2Val eq
    PNUSum pa -> case a of
        UUSum _ x -> PNUSum (parNomShiftLocal c x pa)
    PNCaseUSum ps palts -> case a of
        UCaseUSum s alts -> PNCaseUSum (parNomShiftLocal c s ps) (parNomShiftsLocal c alts palts)
    PNMatchUSum pa palts -> case a of
        UCaseUSum (UUSum tag x) alts -> case parNomTargets alts palts of
            Is alts' -> case shiftNthU c alts' tag of
                Refl -> PNMatchUSum (parNomShiftLocal c x pa) (parNomShiftsLocal c alts palts)
    PNCaseLit ps pa pd -> case a of
        UCaseLit s _ as def -> PNCaseLit (parNomShiftLocal c s ps) (parNomShiftsLocal (Succ c) as pa) (parNomShiftLocal (Succ c) def pd)
    PNMatchLit pa pd -> case a of
        UCaseLit (ULit l) keys as def -> case parNomTargets as pa of
            Is bs -> case parNomTarget def pd of
                Is def' -> case shiftInstU Zero c LEZero (ULit l) (branchAt (findLit l keys) bs def') of
                    Refl -> case shiftBranchAtLocal (Succ c) (findLit l keys) bs def' of
                        Refl -> PNMatchLit (parNomShiftsLocal (Succ c) as pa) (parNomShiftLocal (Succ c) def pd)
    PNCaseR ps palts -> case a of
        UCaseR s alts -> PNCaseR (parNomShiftLocal c s ps) (parNomShiftsLocal c alts palts)
    PNFamily ps -> case a of
        UFam _ as -> PNFamily (parNomShiftsLocal c as ps)
    PNFamilyBeta (Is rules) (Is rhs) (Is env2) chosen steps chosen2 -> case a of
        UFam _ args -> case parNomTargets args steps of
            Is args2 -> case shiftParamsU c env2 (eraseTy rhs) of
                Refl -> PNFamilyBeta (Is rules) (Is rhs) (Is (shiftUs c env2)) (shiftOrdered c rules args chosen) (parNomShiftsLocal c args steps) (shiftOrdered c rules args2 chosen2)
    PNFix pb -> case a of
        UFix b -> PNFix (parNomShiftLocal (Succ c) b pb)
    PNBeta pb pa -> case a of
        UApp (ULam b) x -> case parNomTarget b pb of
            Is b' -> case parNomTarget x pa of
                Is x' -> case shiftInstU Zero c LEZero x' b' of
                    Refl -> PNBeta (parNomShiftLocal (Succ c) b pb) (parNomShiftLocal c x pa)
    PNMatch pas palts -> case a of
        UCase (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatch (parNomShiftsLocal c as pas) (parNomShiftsLocal c alts palts)
    PNMatchR pas palts -> case a of
        UCaseR (UCon _ i as) alts -> case parNomTargets as pas of
            Is as' -> case parNomTargets alts palts of
                Is alts' -> case shiftApplyU c (nthU alts' i) as' of
                    Refl -> case shiftNthU c alts' i of
                        Refl -> PNMatchR (parNomShiftsLocal c as pas) (parNomShiftsLocal c alts palts)
    PNUnroll pb -> case a of
        UFix b -> case parNomTarget b pb of
            Is b' -> case shiftInstU Zero c LEZero (UFix b') b' of
                Refl -> PNUnroll (parNomShiftLocal (Succ c) b pb)

-- | List form of 'parNomShiftLocal'.
parNomShiftsLocal :: foreach (c :: Nat) (as :: List U) -> ParsNom sig as bs -> ParsNom sig (shiftUs c as) (shiftUs c bs)
parNomShiftsLocal _ [] PNNil = PNNil
parNomShiftsLocal c (a : as) (PNCons p ps) = PNCons (parNomShiftLocal c a p) (parNomShiftsLocal c as ps)

-- | Local shifting preservation for 'ParNomStar'.
starNomShiftLocal :: foreach (c :: Nat) (a :: U) -> ParNomStar sig a b -> ParNomStar sig (shiftU c a) (shiftU c b)
starNomShiftLocal _ _ StarRefl = StarRefl
starNomShiftLocal c a (StarStep p rest) = case parNomTarget a p of
    Is a1 -> StarStep (parNomShiftLocal c a p) (starNomShiftLocal c a1 rest)

-- | Lift 'ParNomStar' through a thinning.
parNomStarShiftThin ::
    foreach (th :: Thin) (a :: U) (b :: U) ->
    ParNomStar sig a b ->
    ParNomStar sig (shiftUThin th a) (shiftUThin th b)
parNomStarShiftThin [] _ _ r = r
parNomStarShiftThin (c : cs) a b r = parNomStarShiftThin cs (shiftU c a) (shiftU c b) (starNomShiftLocal c a r)

-- | Weakening of @actUThin@ on any erased expression via 'actEThinWk'.
actUThinWkErase ::
    foreach (th1 :: Thin) (th2 :: Thin) (c :: Nat) (sl :: List CloseItem) (e :: Expr) ->
    actUThin (appendThin th1 th2) c (eraseCloseSub (shiftCloseSubThin th2 sl)) (eraseE e)
        :~: shiftUThin (liftThinN c th2) (actUThin th1 c (eraseCloseSub sl) (eraseE e))
actUThinWkErase th1 th2 c sl e =
    case symEqLocal (eraseActEThin (appendThin th1 th2) c (shiftCloseSubThin th2 sl) e) of
        Refl -> case actEThinWk th1 th2 c sl e of
            Refl -> case eraseShiftEThin (liftThinN c th2) (actEThin th1 c sl e) of
                Refl -> case eraseActEThin th1 c sl e of Refl -> Refl

-- | Build a 'CPModeOk' extension for a term binder from its 'TermBinderKind' and 'EntryRel'.
mkCPModeFromTBK ::
    foreach (sig :: Sig) (tm :: TermMode) (a :: Ty) (st :: VarStatus) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (e1 :: Expr) (e2 :: Expr) ->
    TermBinderKind sig tm a st ->
    EntryRel
        sig
        w
        (ETerm (actTyThin th Zero sl1 a))
        (ETerm (actTyThin th Zero sl2 a))
        (MkCloseItem (RANom (CoRefl unitBody)) e1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CPModeOk
        sig
        (ETerm a : g)
        (st : mctx)
        w0
        w
        th
        (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2)
mkCPModeFromTBK _ _ (TCon d) _ _ _ _ _ th sl1 _ _ _ (TBKLogGround decl) _ ok =
    case actTyThinCon th Zero sl1 d of
        Refl -> CPModeGroundTerm decl Refl ok
mkCPModeFromTBK _ _ (TCon d) _ _ _ _ _ th sl1 _ _ _ (TBKProgGround decl) _ ok =
    case actTyThinCon th Zero sl1 d of
        Refl -> CPModeGroundTerm decl Refl ok
mkCPModeFromTBK _ _ _ _ _ _ _ _ _ _ _ _ _ TBKProgOther _ ok =
    CPModeOtherTerm Refl ok

-- | Build a 'CPModeOk' extension for a 'LetBinderKind' and 'EntryRel'.
mkCPModeFromLBK ::
    foreach (sig :: Sig) (mctx0 :: ModeCtx) (e0 :: Expr) (a :: Ty) (st :: VarStatus) (g :: List Entry) (mctx :: ModeCtx) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (e1 :: Expr) (e2 :: Expr) ->
    LetBinderKind sig mctx0 e0 a st ->
    EntryRel
        sig
        w
        (ETerm (actTyThin th Zero sl1 a))
        (ETerm (actTyThin th Zero sl2 a))
        (MkCloseItem (RANom (CoRefl unitBody)) e1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    CPModeOk
        sig
        (ETerm a : g)
        (st : mctx)
        w0
        w
        th
        (MkCloseItem (RANom (CoRefl unitBody)) e1 : sl1)
        (MkCloseItem (RANom (CoRefl unitBody)) e2 : sl2)
mkCPModeFromLBK _ _ _ (TCon d) _ _ _ _ _ th sl1 _ _ _ (LBKGround decl) _ ok =
    case actTyThinCon th Zero sl1 d of
        Refl -> CPModeGroundTerm decl Refl ok
mkCPModeFromLBK _ mctx0 e0 _ _ _ _ _ _ _ _ _ _ _ LBKOther _ ok =
    case rdepLetOther mctx0 e0 of
        Refl -> CPModeOtherTerm Refl ok

-- | Helper: @modeOfGround tm@ always has @rdepAllowInTy :~: True@.
rdepModeOfGround :: foreach (tm :: TermMode) -> rdepAllowInTy (modeOfGround tm) :~: True
rdepModeOfGround ModeL = Refl
rdepModeOfGround ModeP = Refl

-- | Helper: @shiftTyThin@ distributes over @actTyThin@ on @shiftTyN k a@ via @actTyThinShiftN@.
actTyThinPreCancel ::
    foreach (th :: Thin) (k :: Nat) (pre :: List CloseItem) (slBase :: List CloseItem) (a :: Ty) ->
    SameLenClose k pre ->
    actTyThin th Zero (appendClose pre slBase) (shiftTyN k a) :~: actTyThin th Zero slBase a
actTyThinPreCancel = actTyThinShiftN

-- | Recover the 'VarStatus' of a 'TermBinderKind' at runtime.
tbkStatus :: TermBinderKind sig tm a st -> Is st
tbkStatus (TBKLogGround _) = Is VSFiniteGround
tbkStatus (TBKProgGround _) = Is VSProgGround
tbkStatus TBKProgOther = Is VSProgOther

-- | Recover the 'VarStatus' of a 'LetBinderKind' at runtime.
lbkStatus :: foreach (mc :: ModeCtx) (e :: Expr) -> LetBinderKind sig mc e a st -> Is st
lbkStatus mc e (LBKGround _) = Is (letGroundStatus mc e)
lbkStatus mc e LBKOther = Is (letOtherStatus mc e)

-- | Helper: @telCtx@ commutes with 'appendCtx'.
telCtxAppend ::
    foreach (bs :: List LamB) (g1 :: List Entry) (g2 :: List Entry) ->
    telCtx bs (appendCtx g1 g2) :~: appendCtx (telCtx bs g1) g2
telCtxAppend [] _ _ = Refl
telCtxAppend (MkLamB _ _ a : bs) g1 g2 = telCtxAppend bs (ETerm a : g1) g2

-- | Split witness recovering the local prefix of @mctxOut@ produced by 'FTelKinds'.
type FTelSplit :: ModeCtx -> ModeCtx -> Type
data FTelSplit tailM mctxOut where
    MkFTelSplit :: foreach (outLoc :: ModeCtx) -> mctxOut :~: appendModeCtx outLoc tailM -> FTelSplit tailM mctxOut

-- | Every 'FTelKinds' started from @appendModeCtx accLoc tailM@ ends in @appendModeCtx outLoc tailM@.
fTelKindsSplit ::
    foreach (accLoc :: ModeCtx) (tailM :: ModeCtx) ->
    FTelKinds sig g mctx cbs (appendModeCtx accLoc tailM) mctxOut ->
    FTelSplit tailM mctxOut
fTelKindsSplit accLoc _ FTelNil = MkFTelSplit accLoc Refl
fTelKindsSplit accLoc tailM (FTelCons tbk _ _ _ rest) =
    case tbkStatus tbk of
        Is st -> fTelKindsSplit (st : accLoc) tailM rest

-- | Shared telescope stripping for 'FTyFixNat' and 'FTyFixNatR' (structural on @cbs@).
stripTelFix ::
    forall mctxOut.
    foreach
        (sig :: Sig)
        (gBase :: List Entry)
        (mctxBase :: ModeCtx)
        (w0 :: List Entry)
        (rB :: Ty)
        (w :: List Entry)
        (th :: Thin)
        (slBase1 :: List CloseItem)
        (slBase2 :: List CloseItem)
        (tailPre1 :: List CloseItem)
        (tailPre2 :: List CloseItem)
        (kOff :: Nat)
        (j :: Nat)
        (cbs :: List LamB)
        (gAcc :: List Entry)
        (mctxAcc :: ModeCtx)
        (pre1 :: List CloseItem)
        (pre2 :: List CloseItem)
        (u1 :: U)
        (u2 :: U)
        (caseBody :: Expr) ->
    ClosedU u1 ->
    ClosedU u2 ->
    CPModeOk sig gBase mctxBase w0 w th slBase1 slBase2 ->
    ClosingPair sig gBase w0 w th slBase1 slBase2 ->
    SameLenClose kOff tailPre1 ->
    SameLenClose kOff tailPre2 ->
    SameLenClose j pre1 ->
    SameLenClose j pre2 ->
    CPModeOk sig gAcc mctxAcc w0 w th (appendClose pre1 (appendClose tailPre1 slBase1)) (appendClose pre2 (appendClose tailPre2 slBase2)) ->
    ClosingPair sig gAcc w0 w th (appendClose pre1 (appendClose tailPre1 slBase1)) (appendClose pre2 (appendClose tailPre2 slBase2)) ->
    FTelKinds sig (appendCtx gBase w0) (appendModeCtx mctxBase (coerModeCtx w0)) cbs (appendModeCtx mctxAcc (coerModeCtx w0)) mctxOut ->
    ParNomStar sig u1 (actUThin th Zero (eraseCloseSub (appendClose pre1 (appendClose tailPre1 slBase1))) (eraseE (lamsE (telLift (addNat j kOff) cbs) caseBody))) ->
    ParNomStar sig u2 (actUThin th Zero (eraseCloseSub (appendClose pre2 (appendClose tailPre2 slBase2))) (eraseE (lamsE (telLift (addNat j kOff) cbs) caseBody))) ->
    ( foreach
        (wFin :: List Entry)
        (thFin :: Thin)
        (preFin1 :: List CloseItem)
        (preFin2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx)
        (uFin1 :: U)
        (uFin2 :: U) ->
      mctxOut :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      WorldWk sig thFin w wFin ->
      ClosedU uFin1 ->
      ClosedU uFin2 ->
      SameLenClose (lamsLen j cbs) preFin1 ->
      SameLenClose (lamsLen j cbs) preFin2 ->
      CPModeOk
        sig
        (telCtx (telLift (addNat j kOff) cbs) gAcc)
        mctxOutLoc
        w0
        wFin
        (appendThin th thFin)
        (appendClose preFin1 (appendClose (shiftCloseSubThin thFin tailPre1) (shiftCloseSubThin thFin slBase1)))
        (appendClose preFin2 (appendClose (shiftCloseSubThin thFin tailPre2) (shiftCloseSubThin thFin slBase2))) ->
      ClosingPair
        sig
        (telCtx (telLift (addNat j kOff) cbs) gAcc)
        w0
        wFin
        (appendThin th thFin)
        (appendClose preFin1 (appendClose (shiftCloseSubThin thFin tailPre1) (shiftCloseSubThin thFin slBase1)))
        (appendClose preFin2 (appendClose (shiftCloseSubThin thFin tailPre2) (shiftCloseSubThin thFin slBase2))) ->
      ParNomStar
        sig
        uFin1
        (actUThin (appendThin th thFin) Zero (eraseCloseSub (appendClose preFin1 (appendClose (shiftCloseSubThin thFin tailPre1) (shiftCloseSubThin thFin slBase1)))) (eraseE caseBody)) ->
      ParNomStar
        sig
        uFin2
        (actUThin (appendThin th thFin) Zero (eraseCloseSub (appendClose preFin2 (appendClose (shiftCloseSubThin thFin tailPre2) (shiftCloseSubThin thFin slBase2)))) (eraseE caseBody)) ->
      SemRel sig wFin (shiftTyThin thFin (actTyThin th Zero slBase1 rB)) uFin1 uFin2
    ) ->
    SemRel sig w (actTyThin th Zero slBase1 (arrsTy cbs rB)) u1 u2
stripTelFix _ _ _ _ _ w th slBase1 slBase2 tailPre1 tailPre2 _ _ [] _ mctxAcc pre1 pre2 u1 u2 _ cu1 cu2 _ _ _ _ slc1 slc2 okAcc cpAcc FTelNil red1 red2 cont =
    case appendThinNilR th of
        Refl -> case shiftCloseSubThinNil slBase1 of
            Refl -> case shiftCloseSubThinNil slBase2 of
                Refl -> case shiftCloseSubThinNil tailPre1 of
                    Refl -> case shiftCloseSubThinNil tailPre2 of
                        Refl -> cont w [] pre1 pre2 mctxAcc u1 u2 Refl WWId cu1 cu2 slc1 slc2 okAcc cpAcc red1 red2
  where
    appendThinNilR :: foreach (th0 :: Thin) -> appendThin th0 [] :~: th0
    appendThinNilR [] = Refl
    appendThinNilR (_ : xs) = case appendThinNilR xs of Refl -> Refl
    shiftCloseSubThinNil :: foreach (sl0 :: List CloseItem) -> shiftCloseSubThin [] sl0 :~: sl0
    shiftCloseSubThinNil [] = Refl
    shiftCloseSubThinNil (MkCloseItem _ _ : xs) = case shiftCloseSubThinNil xs of Refl -> Refl
stripTelFix sig gBase mctxBase w0 rB w th slBase1 slBase2 tailPre1 tailPre2 kOff j (MkLamB tm mp a : bs) gAcc mctxAcc pre1 pre2 u1 u2 caseBody cu1 cu2 okBase cpBase slcTail1 slcTail2 slc1 slc2 okAcc cpAcc (FTelCons tbk _ fa nsA restTel) red1 red2 cont =
    let fw = closingPairWorld sig w0 cpBase
        cc = worldCoerCtx fw
        sub1Base = toIrrelCloseSub (closingPairLeft cpBase)
        sub2Base = toIrrelCloseSub (closingPairRight cpBase)
        a1 = actTyThin th Zero slBase1 a
        a2 = actTyThin th Zero slBase2 a
        hkA1 = closeSubKindType sig gBase w0 w th slBase1 a sub1Base (fHasKindToHasKind fa)
        hkA2 = closeSubKindType sig gBase w0 w th slBase2 a sub2Base (fHasKindToHasKind fa)
        eqA12 = lemmaKMasked sig gBase mctxBase w0 w th slBase1 slBase2 a cc sub1Base sub2Base (cpModeToJoinMask sig gBase mctxBase w0 w th slBase1 slBase2 okBase cpBase) fa
        nsA1 = isSizeTyActThin sig gBase w0 w th Zero slBase1 a sub1Base nsA
        nsA2 = isSizeTyActThin sig gBase w0 w th Zero slBase2 a sub2Base nsA
        shA = tyShape a1
        shRest = tyShape (actTyThin th Zero slBase1 (arrsTy bs rB))
        slAll1 = appendClose pre1 (appendClose tailPre1 slBase1)
        slAll2 = appendClose pre2 (appendClose tailPre2 slBase2)
     in case actUThinLam th Zero (eraseCloseSub slAll1) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
            Refl -> case actUThinLam th Zero (eraseCloseSub slAll2) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
                Refl ->
                    let rl1 = MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub slAll1) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) red1
                        rl2 = MkReachesLam (actUThin th (Succ Zero) (eraseCloseSub slAll2) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) red2
                     in case actTyThinArrLifted th Zero slBase1 tm (TTm (EMatch Unmatchable)) mp a (arrsTy bs rB) of
                            Refl -> case actTyThinMatchFlag th Zero slBase1 Unmatchable of
                                Refl ->
                                    MkSemRel
                                        (ShArr tm ShLeaf (tyShape (actTyThin th Zero slBase1 mp)) shA shRest)
                                        Refl
                                        ( SRArr
                                            rl1
                                            rl2
                                            ( \w1 w2 ent ->
                                                case castTrick2 sig shA w a1 a2 w1 w2 fw Refl nsA1 nsA2 hkA1 hkA2 eqA12 ent of
                                                    MkCastTrickRes wExt thExt e1Cast e2Cast wwExt era1 era2 erTerm ->
                                                        let fwExt = worldWkTarget sig w fw wwExt
                                                            ccExt = worldCoerCtx fwExt
                                                            th' = appendThin th thExt
                                                            slBase1' = shiftCloseSubThin thExt slBase1
                                                            slBase2' = shiftCloseSubThin thExt slBase2
                                                            tailPre1' = shiftCloseSubThin thExt tailPre1
                                                            tailPre2' = shiftCloseSubThin thExt tailPre2
                                                            pre1' = shiftCloseSubThin thExt pre1
                                                            pre2' = shiftCloseSubThin thExt pre2
                                                            cpBase' = closingPairWk sig gBase w0 w wExt th thExt slBase1 slBase2 wwExt cpBase
                                                            okBase' = cpModeWk sig gBase mctxBase w0 w wExt th thExt slBase1 slBase2 wwExt okBase
                                                            cpAcc' = closingPairWk sig gAcc w0 w wExt th thExt slAll1 slAll2 wwExt cpAcc
                                                            okAcc' = cpModeWk sig gAcc mctxAcc w0 w wExt th thExt slAll1 slAll2 wwExt okAcc
                                                            slcTail1' = sameLenCloseShift thExt slcTail1
                                                            slcTail2' = sameLenCloseShift thExt slcTail2
                                                            slc1' = sameLenCloseShift thExt slc1
                                                            slc2' = sameLenCloseShift thExt slc2
                                                            cw1 :: ClosedU w1
                                                            cw1 = case era1 of
                                                                Refl -> case erTerm of
                                                                    ERelTerm _ _ _ _ _ _ _ _ de1 _ _ _ -> coerCtxClosedTy sig wExt e1Cast ccExt de1
                                                            cw2 :: ClosedU w2
                                                            cw2 = case era2 of
                                                                Refl -> case erTerm of
                                                                    ERelTerm _ _ _ _ _ _ _ _ _ de2 _ _ -> coerCtxClosedTy sig wExt e2Cast ccExt de2
                                                         in case liftThinNZero thExt of
                                                                Refl -> case shiftUThinClosed thExt u1 cu1 of
                                                                    Refl -> case shiftUThinClosed thExt u2 cu2 of
                                                                        Refl -> case actUThinWkErase th thExt Zero slAll1 (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody) of
                                                                            Refl -> case actUThinWkErase th thExt Zero slAll2 (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody) of
                                                                                Refl -> case actUThinLam th' Zero (eraseCloseSub (shiftCloseSubThin thExt slAll1)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
                                                                                    Refl -> case actUThinLam th' Zero (eraseCloseSub (shiftCloseSubThin thExt slAll2)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody)) of
                                                                                        Refl -> case era1 of
                                                                                            Refl -> case era2 of
                                                                                                Refl ->
                                                                                                    let red1Ext =
                                                                                                            starTrans
                                                                                                                (parNomStarAppLeft w1 (parNomStarShiftThin thExt u1 (actUThin th Zero (eraseCloseSub slAll1) (eraseE (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody))) red1))
                                                                                                                (parNomStarBeta (actUThin th' (Succ Zero) (eraseCloseSub (shiftCloseSubThin thExt slAll1)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) w1)
                                                                                                        red2Ext =
                                                                                                            starTrans
                                                                                                                (parNomStarAppLeft w2 (parNomStarShiftThin thExt u2 (actUThin th Zero (eraseCloseSub slAll2) (eraseE (lamsE (telLift (addNat j kOff) (MkLamB tm mp a : bs)) caseBody))) red2))
                                                                                                                (parNomStarBeta (actUThin th' (Succ Zero) (eraseCloseSub (shiftCloseSubThin thExt slAll2)) (eraseE (lamsE (telLift (Succ (addNat j kOff)) bs) caseBody))) w2)
                                                                                                     in case shiftCloseSubThinAppend thExt pre1 (appendClose tailPre1 slBase1) of
                                                                                                            Refl -> case shiftCloseSubThinAppend thExt pre2 (appendClose tailPre2 slBase2) of
                                                                                                                Refl -> case shiftCloseSubThinAppend thExt tailPre1 slBase1 of
                                                                                                                    Refl -> case shiftCloseSubThinAppend thExt tailPre2 slBase2 of
                                                                                                                        Refl -> case appendCloseAssoc pre1' tailPre1' slBase1' of
                                                                                                                            Refl -> case appendCloseAssoc pre2' tailPre2' slBase2' of
                                                                                                                                Refl -> case actTyThinPreCancel th' (addNat j kOff) (appendClose pre1' tailPre1') slBase1' a (sameLenCloseAppend slc1' slcTail1') of
                                                                                                                                    Refl -> case actTyThinPreCancel th' (addNat j kOff) (appendClose pre2' tailPre2') slBase2' a (sameLenCloseAppend slc2' slcTail2') of
                                                                                                                                        Refl -> case actTyThinWk th thExt Zero slBase1 a of
                                                                                                                                            Refl -> case actTyThinWk th thExt Zero slBase2 a of
                                                                                                                                                Refl -> case actEntryThinTerm th' Zero (appendClose pre1' (appendClose tailPre1' slBase1')) (shiftTyN (addNat j kOff) a) of
                                                                                                                                                    Refl -> case actEntryThinTerm th' Zero (appendClose pre2' (appendClose tailPre2' slBase2')) (shiftTyN (addNat j kOff) a) of
                                                                                                                                                        Refl ->
                                                                                                                                                            let cpNext = CPCons (ETerm (shiftTyN (addNat j kOff) a)) cpAcc' erTerm
                                                                                                                                                             in case tbkStatus tbk of
                                                                                                                                                                    Is stB ->
                                                                                                                                                                        let okNext = mkCPModeFromTBK sig tm (shiftTyN (addNat j kOff) a) stB gAcc mctxAcc w0 wExt th' (appendClose pre1' (appendClose tailPre1' slBase1')) (appendClose pre2' (appendClose tailPre2' slBase2')) e1Cast e2Cast (tbkShiftN (addNat j kOff) tbk) erTerm okAcc'
                                                                                                                                                                            srInner =
                                                                                                                                                                                stripTelFix
                                                                                                                                                                                    @mctxOut
                                                                                                                                                                                    sig
                                                                                                                                                                                    gBase
                                                                                                                                                                                    mctxBase
                                                                                                                                                                                    w0
                                                                                                                                                                                    rB
                                                                                                                                                                                    wExt
                                                                                                                                                                                    th'
                                                                                                                                                                                    slBase1'
                                                                                                                                                                                    slBase2'
                                                                                                                                                                                    tailPre1'
                                                                                                                                                                                    tailPre2'
                                                                                                                                                                                    kOff
                                                                                                                                                                                    (Succ j)
                                                                                                                                                                                    bs
                                                                                                                                                                                    (ETerm (shiftTyN (addNat j kOff) a) : gAcc)
                                                                                                                                                                                    (stB : mctxAcc)
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) e1Cast : pre1')
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) e2Cast : pre2')
                                                                                                                                                                                    (UApp u1 w1)
                                                                                                                                                                                    (UApp u2 w2)
                                                                                                                                                                                    caseBody
                                                                                                                                                                                    (SUApp cu1 cw1)
                                                                                                                                                                                    (SUApp cu2 cw2)
                                                                                                                                                                                    okBase'
                                                                                                                                                                                    cpBase'
                                                                                                                                                                                    slcTail1'
                                                                                                                                                                                    slcTail2'
                                                                                                                                                                                    (SLCSucc slc1')
                                                                                                                                                                                    (SLCSucc slc2')
                                                                                                                                                                                    okNext
                                                                                                                                                                                    cpNext
                                                                                                                                                                                    restTel
                                                                                                                                                                                    red1Ext
                                                                                                                                                                                    red2Ext
                                                                                                                                                                                    ( \wFin thFin preFin1 preFin2 mctxOutLoc uFin1 uFin2 eqOut wwFin cuFin1 cuFin2 slcFin1 slcFin2 okFin cpFin redFin1 redFin2 ->
                                                                                                                                                                                        case appendThinAssocLocal th thExt thFin of
                                                                                                                                                                                            Refl -> case shiftCloseSubThinAppendThin thExt thFin slBase1 of
                                                                                                                                                                                                Refl -> case shiftCloseSubThinAppendThin thExt thFin slBase2 of
                                                                                                                                                                                                    Refl -> case shiftCloseSubThinAppendThin thExt thFin tailPre1 of
                                                                                                                                                                                                        Refl -> case shiftCloseSubThinAppendThin thExt thFin tailPre2 of
                                                                                                                                                                                                            Refl -> case shiftTyThinAppend thExt thFin (actTyThin th Zero slBase1 rB) of
                                                                                                                                                                                                                Refl -> case actTyThinWk th thExt Zero slBase1 rB of
                                                                                                                                                                                                                    Refl ->
                                                                                                                                                                                                                        cont
                                                                                                                                                                                                                            wFin
                                                                                                                                                                                                                            (appendThin thExt thFin)
                                                                                                                                                                                                                            preFin1
                                                                                                                                                                                                                            preFin2
                                                                                                                                                                                                                            mctxOutLoc
                                                                                                                                                                                                                            uFin1
                                                                                                                                                                                                                            uFin2
                                                                                                                                                                                                                            eqOut
                                                                                                                                                                                                                            (worldWkComp wwExt wwFin)
                                                                                                                                                                                                                            cuFin1
                                                                                                                                                                                                                            cuFin2
                                                                                                                                                                                                                            slcFin1
                                                                                                                                                                                                                            slcFin2
                                                                                                                                                                                                                            okFin
                                                                                                                                                                                                                            cpFin
                                                                                                                                                                                                                            redFin1
                                                                                                                                                                                                                            redFin2
                                                                                                                                                                                    )
                                                                                                                                                                         in case actTyThinWk th thExt Zero slBase1 (arrsTy bs rB) of
                                                                                                                                                                                Refl -> case semRelStrengthenWk sig w wExt thExt (actTyThin th Zero slBase1 (arrsTy bs rB)) (UApp u1 w1) (UApp u2 w2) fw wwExt srInner of
                                                                                                                                                                                    MkSemRel _ Refl srRes -> srRes
                                            )
                                        )
  where
    tbkShiftN :: foreach (n :: Nat) -> TermBinderKind sig0 tm0 a0 st0 -> TermBinderKind sig0 tm0 (shiftTyN n a0) st0
    tbkShiftN n (TBKLogGround decl) = case groundDeclIdxIs decl of
        Is d0 -> case shiftTyNConLocal n d0 of Refl -> TBKLogGround decl
    tbkShiftN n (TBKProgGround decl) = case groundDeclIdxIs decl of
        Is d0 -> case shiftTyNConLocal n d0 of Refl -> TBKProgGround decl
    tbkShiftN _ TBKProgOther = TBKProgOther
    shiftTyNConLocal :: foreach (n :: Nat) (d0 :: Nat) -> shiftTyN n (TCon d0) :~: TCon d0
    shiftTyNConLocal Zero _ = Refl
    shiftTyNConLocal (Succ n) d0 = case shiftTyNConLocal n d0 of Refl -> Refl
    appendThinAssocLocal :: foreach (a0 :: Thin) (b0 :: Thin) (c0 :: Thin) -> appendThin (appendThin a0 b0) c0 :~: appendThin a0 (appendThin b0 c0)
    appendThinAssocLocal [] _ _ = Refl
    appendThinAssocLocal (_ : xs) b0 c0 = case appendThinAssocLocal xs b0 c0 of Refl -> Refl
    shiftCloseSubThinAppendThin ::
        foreach (t1 :: Thin) (t2 :: Thin) (sl0 :: List CloseItem) ->
        shiftCloseSubThin t2 (shiftCloseSubThin t1 sl0) :~: shiftCloseSubThin (appendThin t1 t2) sl0
    shiftCloseSubThinAppendThin _ _ [] = Refl
    shiftCloseSubThinAppendThin t1 t2 (MkCloseItem k0 e0 : rest) =
        case shiftRArgThinAppend t1 t2 k0 of
            Refl -> case shiftEThinAppend t1 t2 e0 of
                Refl -> case shiftCloseSubThinAppendThin t1 t2 rest of Refl -> Refl

-- | Helper: @actTyThin th Zero (MkCloseItem k0 e0 : sl) t :~: instTm (actTyThin th (Succ Zero) sl t) e0@ for term/ret items.
actTyThinConsInstTm ::
    foreach (th :: Thin) (e0 :: Expr) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th Zero (MkCloseItem (RANom (CoRefl unitBody)) e0 : sl) t :~: instTm (actTyThin th (Succ Zero) sl t) e0
actTyThinConsInstTm _ _ _ _ = Refl

-- | Helper: @actTyThin th Zero (MkCloseItem (RANom co0) (ETy unitBody) : sl) t :~: instCo (actTyThin th (Succ Zero) sl t) co0@.
actTyThinConsInstCo ::
    foreach (th :: Thin) (co0 :: Co) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th Zero (MkCloseItem (RANom co0) (ETy unitBody) : sl) t :~: instCo (actTyThin th (Succ Zero) sl t) co0
actTyThinConsInstCo _ _ _ _ = Refl

-- | Helper: @natValue d n@ has a 'HasKind' derivation in any context for @TCon d@.
natDeclHasKind :: Lookup sig d (NatDecl m d) -> HasKind sig g (TCon d) KType
natDeclHasKind lk = KCon lk

{- | Helper: split a 'SameLenClose (Succ len) pre' into its leading @len@ items and its final element (at the tail).
Actually, in @fixNatLoop@, @pre@ starts as @[xItem]@ and @stripTelFix@ pushes @len@ items in front, so
@preFin = appendClose args [xItem]@? Wait: we only need the index @len@ of @xItem@ in @preFin@!
Let's track @SameLenClose k pre@ directly: @stripTelFix@ starts with @pre = []@ if we put @xItem@ into @slBase@!
Wait: in @FTyFixNat@, @cbs@ is lifted by @Succ Zero@ (1 shift past @x@), so keeping @pre1 = [xItem]@ puts @xItem@ at the tail of @preFin@.
Let's prove a tiny lookup lemma on @appendClose pre (x : sl)@ vs @SameLenClose (Succ n)@ by keeping @xItem@ SEPARATE!
-}

-- | Helper: @actUThin@ on @UVar len@ when @pre@ has length @len@ and @xItem@ follows immediately.
actUThinFixScrut ::
    foreach (th :: Thin) (len :: Nat) (pre :: List CloseItem) (xU :: U) (sl :: List CloseItem) ->
    SameLenClose len pre ->
    ClosedU xU ->
    actUThin th Zero (appendUs (eraseCloseSub pre) (xU : eraseCloseSub sl)) (UVar len) :~: xU
actUThinFixScrut th len pre xU sl slc cx =
    actUThinLookupClosed th len (eraseCloseSub pre) xU (eraseCloseSub sl) (sameLenCloseErase slc) cx

-- | Helper: @shiftRArgThin th (RANom (CoRefl unitBody)) :~: RANom (CoRefl unitBody)@.
shiftRArgUnitThinLocal :: foreach (th :: Thin) -> shiftRArgThin th (RANom (CoRefl unitBody)) :~: RANom (CoRefl unitBody)
shiftRArgUnitThinLocal [] = Refl
shiftRArgUnitThinLocal (_ : cs) = shiftRArgUnitThinLocal cs

-- | Helper: @shiftCloseItemThin th@ leaves a closed numeral item unchanged.
shiftCloseItemUnitNat1 ::
    foreach (th :: Thin) (d :: Nat) (n :: Nat) ->
    shiftCloseItemThin th (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n))
        :~: MkCloseItem (RANom (CoRefl unitBody)) (natValue d n)
shiftCloseItemUnitNat1 th d n =
    case shiftRArgUnitThinLocal th of
        Refl -> case shiftEThinNatValue th d n of Refl -> Refl

-- | Helper: @shiftCloseSubThin th@ leaves a closed numeral item at the head unchanged.
shiftCloseItemUnitNat ::
    foreach (th :: Thin) (d :: Nat) (n :: Nat) (sl :: List CloseItem) ->
    shiftCloseSubThin th (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : sl)
        :~: MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : shiftCloseSubThin th sl
shiftCloseItemUnitNat th d n _ =
    case shiftRArgUnitThinLocal th of
        Refl -> case shiftEThinNatValue th d n of Refl -> Refl

-- | Helper: @lamsLen (Succ k) cbs :~: Succ (lamsLen k cbs)@.
lamsLenSuccLeft :: foreach (k :: Nat) (cbs :: List LamB) -> lamsLen (Succ k) cbs :~: Succ (lamsLen k cbs)
lamsLenSuccLeft _ [] = Refl
lamsLenSuccLeft k (_ : bs) = lamsLenSuccLeft (Succ k) bs

-- | Helper: @SameLenClose k (appendClose pre [x])@ implies @k ~ Succ n@ via snoc; here we prove @SameLenClose (addNat n m) (appendClose xs ys)@.
sameLenCloseAppend :: SameLenClose n xs -> SameLenClose m ys -> SameLenClose (addNat n m) (appendClose xs ys)
sameLenCloseAppend SLCZero s2 = s2
sameLenCloseAppend (SLCSucc s1) s2 = SLCSucc (sameLenCloseAppend s1 s2)

-- | Helper: @addNat n Zero :~: n@.
addNatZeroR :: foreach (n :: Nat) -> addNat n Zero :~: n
addNatZeroR Zero = Refl
addNatZeroR (Succ n) = case addNatZeroR n of Refl -> Refl

-- | Helper: @addNat n (Succ m) :~: Succ (addNat n m)@.
addNatSuccR :: foreach (n :: Nat) (m :: Nat) -> addNat n (Succ m) :~: Succ (addNat n m)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ n) m = case addNatSuccR n m of Refl -> Refl

-- | Helper: @lamsLen n cbs :~: addNat n (lamsLen Zero cbs)@ (actually @lamsLen (addNat n k) cbs@).
lamsLenAdd :: foreach (n :: Nat) (m :: Nat) (cbs :: List LamB) -> lamsLen (addNat n m) cbs :~: addNat (lamsLen n cbs) m
lamsLenAdd _ _ [] = Refl
lamsLenAdd n m (_ : bs) = lamsLenAdd (Succ n) m bs

-- | Peano recursor loop for 'FTyFixNat' (structural on @n :: Nat@, outside the mutual SCC of @T-sem@).
fixNatLoop ::
    forall m mctxTel stIh.
    foreach
        (sig :: Sig)
        (w0 :: List Entry)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (d :: Nat)
        (a :: Ty)
        (tm :: TermMode)
        (mp :: Ty)
        (cbs :: List LamB)
        (rB :: Ty)
        (q :: Ty)
        (r :: Ty)
        (z :: Expr)
        (tm2 :: TermMode)
        (mp2 :: Ty)
        (a2 :: Ty)
        (s :: Expr)
        (mfA :: Ty)
        (mpA :: Ty)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (n :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    HasType sig (appendCtx g w0) (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s) (TArr tm mfA mpA TypeHeadLifted TypeHeadLifted (TCon d) (arrsTy cbs rB)) ->
    FTelKinds sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) cbs (modeOfGround tm : appendModeCtx mctx (coerModeCtx w0)) mctxTel ->
    TermBinderKind sig ModeP (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) stIh ->
    isSizeTy rB :~: False ->
    HasKind sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) KType ->
    HasKind sig w (actTyThin th Zero sl2 (arrsTy cbs rB)) KType ->
    TyEq sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) (actTyThin th Zero sl2 (arrsTy cbs rB)) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ( foreach
        (wZ :: List Entry)
        (thZ :: Thin)
        (slZ1 :: List CloseItem)
        (slZ2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) mctxOutLoc w0 wZ thZ slZ1 slZ2 ->
      ClosingPair sig (telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) w0 wZ thZ slZ1 slZ2 ->
      FundTermRes
        sig
        wZ
        (actTyThin thZ Zero slZ1 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actTyThin thZ Zero slZ2 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actUThin thZ Zero (eraseCloseSub slZ1) (eraseE z))
        (actUThin thZ Zero (eraseCloseSub slZ2) (eraseE z))
    ) ->
    ( foreach
        (wS :: List Entry)
        (thS :: Thin)
        (slS1 :: List CloseItem)
        (slS2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk
        sig
        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
        (stIh : modeOfGround tm : mctxOutLoc)
        w0
        wS
        thS
        slS1
        slS2 ->
      ClosingPair
        sig
        (ETerm (shiftTyN (Succ (Succ (lamsLen Zero cbs))) (arrsTy cbs rB)) : ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g))
        w0
        wS
        thS
        slS1
        slS2 ->
      FundTermRes
        sig
        wS
        (actTyThin thS Zero slS1 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actTyThin thS Zero slS2 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actUThin thS Zero (eraseCloseSub slS1) (eraseE s))
        (actUThin thS Zero (eraseCloseSub slS2) (eraseE s))
    ) ->
    SemRel
        sig
        w
        (actTyThin th Zero sl1 (arrsTy cbs rB))
        (UApp (actUThin th Zero (eraseCloseSub sl1) (eraseE (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s))) (eraseE (natValue d n)))
        (UApp (actUThin th Zero (eraseCloseSub sl2) (eraseE (natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s))) (eraseE (natValue d n)))
fixNatLoop sig w0 g mctx d a tm mp cbs rB q r z tm2 mp2 a2 s mfA mpA w th sl1 sl2 n lk dF ftel tbkIh nsRB hkArr1 hkArr2 eqArr ok cp zFn sFn =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        decl = GroundNatDecl lk
        fixE = natFixN d a tm mp (telLift (Succ Zero) cbs) q r z tm2 mp2 a2 s
        df1 = closeSubTy sig g w0 w th sl1 fixE (closingPairLeft cp) dF
        df2 = closeSubTy sig g w0 w th sl2 fixE (closingPairRight cp) dF
        cf1 :: ClosedU (actUThin th Zero (eraseCloseSub sl1) (eraseE fixE))
        cf1 = case eraseActEThin th Zero sl1 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl1 fixE) cc df1
        cf2 :: ClosedU (actUThin th Zero (eraseCloseSub sl2) (eraseE fixE))
        cf2 = case eraseActEThin th Zero sl2 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl2 fixE) cc df2
        uF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE fixE)
        uF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE fixE)
        xE = natValue d n
        xU = eraseE xE
        cxU = natValueClosed d n
        hkD = natDeclHasKind lk :: HasKind sig w (TCon d) KType
        dx = groundValueInWorld sig w d xE fw decl (NatValue n)
        erX = ERelTerm (TCon d) (TCon d) xE xE Refl Refl hkD hkD dx dx (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement xE decl (NatValue n) StarRefl StarRefl)))
        bsL = telLift (Succ Zero) cbs
        lenN = lamsLen Zero cbs
        unfoldedCase =
            ECase
                (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) q)
                (EVar lenN)
                (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) r)
                [ z
                , ELam
                    tm2
                    (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2)
                    (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2)
                    (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s)
                ]
        unrollFix ::
            foreach (us :: List U) ->
            ParNomStar
                sig
                (UApp (actUThin th Zero us (eraseE fixE)) xU)
                (actUThin th Zero (xU : us) (eraseE (lamsE bsL unfoldedCase)))
        unrollFix us =
            let lamBody = eraseE (ELam tm mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bsL) (natCaseN (lamsLen Zero bsL) q r z tm2 mp2 a2 s)))
                eqUnfold ::
                    actUThin th Zero us (substU Zero (eraseE fixE) lamBody)
                        :~: ULam (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase)))
                eqUnfold =
                    case lamsLenTelLift Zero (Succ Zero) cbs of
                        Refl -> case eraseUnfoldNatFixN d fixE tm mp bsL q r z tm2 mp2 a2 s of
                            Refl -> actUThinLam th Zero us (eraseE (lamsE bsL unfoldedCase))
             in case actUThinFix th Zero us lamBody of
                    Refl -> case actUThinSubstZero th Zero us (eraseE fixE) lamBody of
                        Refl -> case eqUnfold of
                            Refl ->
                                starTrans
                                    (parNomStarAppLeft xU (parNomStarUnroll (actUThin th (Succ Zero) us lamBody)))
                                    (parNomStarBeta (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase))) xU)
     in case actEntryThinTerm th Zero sl1 (TCon d) of
            Refl -> case actEntryThinTerm th Zero sl2 (TCon d) of
                Refl -> case actTyThinCon th Zero sl1 d of
                    Refl -> case actTyThinCon th Zero sl2 d of
                        Refl ->
                            let cpX = CPCons (ETerm (TCon d)) cp erX
                                okX = CPModeGroundTerm decl Refl ok
                             in stripTelFix
                                    @mctxTel
                                    sig
                                    g
                                    mctx
                                    w0
                                    rB
                                    w
                                    th
                                    sl1
                                    sl2
                                    [MkCloseItem (RANom (CoRefl unitBody)) (natValue d n)]
                                    [MkCloseItem (RANom (CoRefl unitBody)) (natValue d n)]
                                    (Succ Zero)
                                    Zero
                                    cbs
                                    (ETerm (TCon d) : g)
                                    (modeOfGround tm : mctx)
                                    []
                                    []
                                    (UApp uF1 xU)
                                    (UApp uF2 xU)
                                    unfoldedCase
                                    (SUApp cf1 cxU)
                                    (SUApp cf2 cxU)
                                    ok
                                    cp
                                    (SLCSucc SLCZero)
                                    (SLCSucc SLCZero)
                                    SLCZero
                                    SLCZero
                                    okX
                                    cpX
                                    ftel
                                    (unrollFix (eraseCloseSub sl1))
                                    (unrollFix (eraseCloseSub sl2))
                                    ( \wFin thFin preFin1 preFin2 mctxOutLoc uFin1 uFin2 eqOut wwFin _ _ slcFin1 slcFin2 okFin cpFin redFin1 redFin2 ->
                                        let fwFin = worldWkTarget sig w fw wwFin
                                            thAll = appendThin th thFin
                                         in case shiftCloseItemUnitNat1 thFin d n of
                                                Refl -> case liftThinNZero thFin of
                                                    Refl -> case n of
                                                        Zero ->
                                                            case zFn
                                                                wFin
                                                                thAll
                                                                (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))
                                                                (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))
                                                                mctxOutLoc
                                                                eqOut
                                                                okFin
                                                                cpFin of
                                                                MkFundTermRes _ _ _ srZ ->
                                                                    case actUThinCase thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (UVar lenN) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))] of
                                                                        Refl -> case actUThinCase thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (UVar lenN) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))] of
                                                                            Refl -> case eraseCloseSubAppend preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1) of
                                                                                Refl -> case eraseCloseSubAppend preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2) of
                                                                                    Refl -> case actUThinFixScrut thAll lenN preFin1 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl1) slcFin1 cxU of
                                                                                        Refl -> case actUThinFixScrut thAll lenN preFin2 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl2) slcFin2 cxU of
                                                                                            Refl ->
                                                                                                let redZ1 = starTrans redFin1 (parNomStarCaseNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))]) StarRefl)
                                                                                                    redZ2 = starTrans redFin2 (parNomStarCaseNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) [eraseE z, eraseE (ELam tm2 (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2) (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2) (substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s))]) StarRefl)
                                                                                                 in case appendCloseAssoc preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero)] (shiftCloseSubThin thFin sl1) of
                                                                                                        Refl -> case actTyThinShiftN thAll (Succ lenN) (appendClose preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero)]) (shiftCloseSubThin thFin sl1) rB (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero)) slcFin1) of
                                                                                                            Refl -> case actTyThinWk th thFin Zero sl1 rB of
                                                                                                                Refl -> semRelExpandBoth sig wFin (shiftTyThin thFin (actTyThin th Zero sl1 rB)) uFin1 (actUThin thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z)) uFin2 (actUThin thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z)) redZ1 redZ2 srZ
                                                        Succ predN ->
                                                            let ihSR0 = fixNatLoop @m @mctxTel @stIh sig w0 g mctx d a tm mp cbs rB q r z tm2 mp2 a2 s mfA mpA w th sl1 sl2 predN lk dF ftel tbkIh nsRB hkArr1 hkArr2 eqArr ok cp zFn sFn
                                                                ihSR = semRelWk sig w wFin thFin (actTyThin th Zero sl1 (arrsTy cbs rB)) (UApp uF1 (eraseE (natValue d predN))) (UApp uF2 (eraseE (natValue d predN))) fw wwFin ihSR0
                                                                predE = natValue d predN
                                                                predU = eraseE predE
                                                                hkDFin = natDeclHasKind lk :: HasKind sig wFin (TCon d) KType
                                                                dPred = groundValueInWorld sig wFin d predE fwFin decl (NatValue predN)
                                                                erPred = ERelTerm (TCon d) (TCon d) predE predE Refl Refl hkDFin hkDFin dPred dPred (tyEqRefl sig wFin (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement predE decl (NatValue predN) StarRefl StarRefl)))
                                                                wkFin = worldWkToCoerWk wwFin
                                                                df1Fin = coerWkTy sig w (actEThin th Zero sl1 fixE) wkFin df1
                                                                df2Fin = coerWkTy sig w (actEThin th Zero sl2 fixE) wkFin df2
                                                                ihE1 = EApp (shiftEThin thFin (actEThin th Zero sl1 fixE)) predE
                                                                ihE2 = EApp (shiftEThin thFin (actEThin th Zero sl2 fixE)) predE
                                                                hkArr1Fin = coerWkKindType sig w (actTyThin th Zero sl1 (arrsTy cbs rB)) thFin wkFin hkArr1
                                                                hkArr2Fin = coerWkKindType sig w (actTyThin th Zero sl2 (arrsTy cbs rB)) thFin wkFin hkArr2
                                                                eqArrFin = tyEqWk sig w wFin thFin (actTyThin th Zero sl1 (arrsTy cbs rB)) (actTyThin th Zero sl2 (arrsTy cbs rB)) cc wkFin eqArr
                                                                sStepBody = substE Zero (termRepl (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero))) s
                                                                redSucc ::
                                                                    foreach (sl0 :: List CloseItem) (pre0 :: List CloseItem) (u0 :: U) (uF0 :: U) (ihE0 :: Expr) ->
                                                                    SameLenClose lenN pre0 ->
                                                                    ClosedU uF0 ->
                                                                    uF0 :~: actUThin th Zero (eraseCloseSub sl0) (eraseE fixE) ->
                                                                    eraseE ihE0 :~: UApp uF0 predU ->
                                                                    ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE unfoldedCase)) ->
                                                                    ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE0 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE s))
                                                                redSucc sl0 pre0 u0 uF0 ihE0 slc0 cuF0 eqUF eqIh redU =
                                                                    let altsU = [eraseE z, ULam (eraseE sStepBody)]
                                                                     in case actUThinCase thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UVar lenN) altsU of
                                                                            Refl -> case eraseCloseSubAppend pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0) of
                                                                                Refl -> case actUThinFixScrut thAll lenN pre0 (UCon (Succ d) (Succ Zero) [predU]) (shiftCloseSubThin thFin sl0) slc0 cxU of
                                                                                    Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody) of
                                                                                        Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (EApp (shiftEN (Succ (Succ lenN)) fixE) (EVar Zero)) s of
                                                                                            Refl -> case actUThinSubstZero thAll Zero (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UApp (eraseE (shiftEN (Succ (Succ lenN)) fixE)) (UVar Zero)) (eraseE s) of
                                                                                                Refl -> case actUThinApp thAll Zero (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE (shiftEN (Succ (Succ lenN)) fixE)) (UVar Zero) of
                                                                                                    Refl -> case eraseShiftEN (Succ (Succ lenN)) fixE of
                                                                                                        Refl -> case appendCloseAssoc pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl0) of
                                                                                                            Refl -> case eraseCloseSubAppend (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl0) of
                                                                                                                Refl -> case actUThinShiftUN thAll (Succ (Succ lenN)) (predU : eraseCloseSub (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))])) (eraseCloseSub (shiftCloseSubThin thFin sl0)) (eraseE fixE) (SLUSucc (sameLenCloseErase (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slc0))) of
                                                                                                                    Refl -> case actUThinWkErase th thFin Zero sl0 fixE of
                                                                                                                        Refl -> case eqUF of
                                                                                                                            Refl -> case shiftUThinClosed thFin uF0 cuF0 of
                                                                                                                                Refl -> case actUThinShiftVarZero thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) of
                                                                                                                                    Refl -> case eqIh of
                                                                                                                                        Refl ->
                                                                                                                                            starTrans
                                                                                                                                                redU
                                                                                                                                                ( starTrans
                                                                                                                                                    (parNomStarCaseUnary (Succ d) (Succ Zero) predU (actUsThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) altsU) StarRefl)
                                                                                                                                                    (parNomStarBeta @sig (actUThin thAll (Succ Zero) (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody)) predU)
                                                                                                                                                )
                                                             in case actTyThinArrLifted th Zero sl1 tm mfA mpA (TCon d) (arrsTy cbs rB) of
                                                                    Refl -> case actTyThinArrLifted th Zero sl2 tm mfA mpA (TCon d) (arrsTy cbs rB) of
                                                                        Refl -> case shiftTyThinArrLocal thFin tm (actTyThin th Zero sl1 mfA) (actTyThin th Zero sl1 mpA) (TCon d) (actTyThin th Zero sl1 (arrsTy cbs rB)) of
                                                                            Refl -> case shiftTyThinArrLocal thFin tm (actTyThin th Zero sl2 mfA) (actTyThin th Zero sl2 mpA) (TCon d) (actTyThin th Zero sl2 (arrsTy cbs rB)) of
                                                                                Refl -> case shiftTyThinConLocal thFin d of
                                                                                    Refl -> case eraseActEThin th Zero sl1 fixE of
                                                                                        Refl -> case eraseActEThin th Zero sl2 fixE of
                                                                                            Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl1 fixE) cf1 of
                                                                                                Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl2 fixE) cf2 of
                                                                                                    Refl -> case actEntryThinTerm thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (TCon d) of
                                                                                                        Refl -> case actEntryThinTerm thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (TCon d) of
                                                                                                            Refl -> case actTyThinCon thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) d of
                                                                                                                Refl -> case actTyThinCon thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) d of
                                                                                                                    Refl ->
                                                                                                                        let dIh1 = TyApp df1Fin dPred
                                                                                                                            dIh2 = TyApp df2Fin dPred
                                                                                                                            erIh =
                                                                                                                                ERelTerm
                                                                                                                                    (shiftTyThin thFin (actTyThin th Zero sl1 (arrsTy cbs rB)))
                                                                                                                                    (shiftTyThin thFin (actTyThin th Zero sl2 (arrsTy cbs rB)))
                                                                                                                                    ihE1
                                                                                                                                    ihE2
                                                                                                                                    (semRelNotSize (shiftTyThin thFin (actTyThin th Zero sl1 (arrsTy cbs rB))) ihSR)
                                                                                                                                    (tyEqNotSize (shiftTyThin thFin (actTyThin th Zero sl1 (arrsTy cbs rB))) (shiftTyThin thFin (actTyThin th Zero sl2 (arrsTy cbs rB))) eqArrFin ihSR)
                                                                                                                                    hkArr1Fin
                                                                                                                                    hkArr2Fin
                                                                                                                                    dIh1
                                                                                                                                    dIh2
                                                                                                                                    eqArrFin
                                                                                                                                    ihSR
                                                                                                                            cpPred = CPCons (ETerm (TCon d)) cpFin erPred
                                                                                                                         in case appendCloseAssoc preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl1) of
                                                                                                                                Refl -> case appendCloseAssoc preFin2 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl2) of
                                                                                                                                    Refl -> case actTyThinShiftN thAll (Succ (Succ lenN)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl1) (arrsTy cbs rB) (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slcFin1)) of
                                                                                                                                        Refl -> case actTyThinShiftN thAll (Succ (Succ lenN)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl2) (arrsTy cbs rB) (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slcFin2)) of
                                                                                                                                            Refl -> case actTyThinWk th thFin Zero sl1 (arrsTy cbs rB) of
                                                                                                                                                Refl -> case actTyThinWk th thFin Zero sl2 (arrsTy cbs rB) of
                                                                                                                                                    Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) of
                                                                                                                                                        Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) of
                                                                                                                                                            Refl ->
                                                                                                                                                                let cpIh = CPCons (ETerm (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB))) cpPred erIh
                                                                                                                                                                 in case tbkStatus tbkIh of
                                                                                                                                                                        Is stIhVal ->
                                                                                                                                                                            let okIh = mkCPModeFromTBK sig ModeP (shiftTyN (Succ (Succ lenN)) (arrsTy cbs rB)) stIhVal (ETerm (TCon d) : telCtx (telLift (Succ Zero) cbs) (ETerm (TCon d) : g)) (modeOfGround tm : mctxOutLoc) w0 wFin thAll (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) ihE1 ihE2 tbkIh erIh (CPModeGroundTerm decl Refl okFin)
                                                                                                                                                                                redS1 = redSucc sl1 preFin1 uFin1 uF1 ihE1 slcFin1 cf1 Refl Refl redFin1
                                                                                                                                                                                redS2 = redSucc sl2 preFin2 uFin2 uF2 ihE2 slcFin2 cf2 Refl Refl redFin2
                                                                                                                                                                             in case sFn
                                                                                                                                                                                    wFin
                                                                                                                                                                                    thAll
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))
                                                                                                                                                                                    (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))
                                                                                                                                                                                    mctxOutLoc
                                                                                                                                                                                    eqOut
                                                                                                                                                                                    okIh
                                                                                                                                                                                    cpIh of
                                                                                                                                                                                    MkFundTermRes _ _ _ srS ->
                                                                                                                                                                                        case actTyThinShiftN thAll (Succ (Succ (Succ lenN))) (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl1) rB (SLCSucc (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slcFin1))) of
                                                                                                                                                                                            Refl -> case actTyThinWk th thFin Zero sl1 rB of
                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                    semRelExpandBoth
                                                                                                                                                                                                        sig
                                                                                                                                                                                                        wFin
                                                                                                                                                                                                        (shiftTyThin thFin (actTyThin th Zero sl1 rB))
                                                                                                                                                                                                        uFin1
                                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))) (eraseE s))
                                                                                                                                                                                                        uFin2
                                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))) (eraseE s))
                                                                                                                                                                                                        redS1
                                                                                                                                                                                                        redS2
                                                                                                                                                                                                        srS
                                    )
  where
    shiftTyThinArrLocal ::
        foreach (th0 :: Thin) (tm0 :: TermMode) (mf0 :: Ty) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        shiftTyThin th0 (TArr tm0 mf0 mp0 TypeHeadLifted TypeHeadLifted a0 b0) :~: TArr tm0 (shiftTyThin th0 mf0) (shiftTyThin th0 mp0) TypeHeadLifted TypeHeadLifted (shiftTyThin th0 a0) (shiftTyThin th0 b0)
    shiftTyThinArrLocal [] _ _ _ _ _ = Refl
    shiftTyThinArrLocal (c0 : cs) tm0 mf0 mp0 a0 b0 = shiftTyThinArrLocal cs tm0 (shiftTy c0 mf0) (shiftTy c0 mp0) (shiftTy c0 a0) (shiftTy c0 b0)
    shiftTyThinConLocal :: foreach (th0 :: Thin) (d0 :: Nat) -> shiftTyThin th0 (TCon d0) :~: TCon d0
    shiftTyThinConLocal [] _ = Refl
    shiftTyThinConLocal (_ : cs) d0 = shiftTyThinConLocal cs d0

-- | Peano recursor loop for 'FTyFixNatR' (structural on @n :: Nat@, outside the mutual SCC of @T-sem@).
fixNatRLoop ::
    forall m mctxTel stIh.
    foreach
        (sig :: Sig)
        (w0 :: List Entry)
        (g :: List Entry)
        (mctx :: ModeCtx)
        (d :: Nat)
        (a :: Ty)
        (tm :: TermMode)
        (vis :: RetVis)
        (mp :: Ty)
        (cbs :: List LamB)
        (rB :: Ty)
        (q :: Ty)
        (i :: Ty)
        (co :: Co)
        (r :: Ty)
        (z :: Expr)
        (tm2 :: TermMode)
        (vis2 :: RetVis)
        (mp2 :: Ty)
        (a2 :: Ty)
        (s :: Expr)
        (mpA :: Ty)
        (w :: List Entry)
        (th :: Thin)
        (sl1 :: List CloseItem)
        (sl2 :: List CloseItem)
        (n :: Nat) ->
    Lookup sig d (NatDecl m d) ->
    HasType sig (appendCtx g w0) (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s) (TPi tm vis mpA (TCon d) (arrsTy cbs rB)) ->
    FTelKinds sig (ERet (TCon d) : appendCtx g w0) (modeOfGround tm : appendModeCtx mctx (coerModeCtx w0)) cbs (modeOfGround tm : appendModeCtx mctx (coerModeCtx w0)) mctxTel ->
    TermBinderKind sig ModeP (RetIhTy (lamsLen Zero cbs) (arrsTy cbs rB)) stIh ->
    isSizeTy rB :~: False ->
    FHasKind sig (appendCtx g w0) (appendModeCtx mctx (coerModeCtx w0)) (TPi tm vis mpA (TCon d) (arrsTy cbs rB)) KType ->
    FHasKind sig (telCtx (telLift Zero cbs) (ERet (TCon d) : appendCtx g w0)) mctxTel i (KVal (TCon d)) ->
    FCoHas sig (telCtx (telLift Zero cbs) (ERet (TCon d) : appendCtx g w0)) mctxTel co i (TVar (lamsLen Zero cbs)) ->
    CPModeOk sig g mctx w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ( foreach
        (wC :: List Entry)
        (thC :: Thin)
        (slC1 :: List CloseItem)
        (slC2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) mctxOutLoc w0 wC thC slC1 slC2 ->
      ClosingPair sig (telCtx (telLift Zero cbs) (ERet (TCon d) : g)) w0 wC thC slC1 slC2 ->
      TyEq sig wC (actTyThin thC Zero slC1 i) (actTyThin thC Zero slC1 (TVar (lamsLen Zero cbs)))
    ) ->
    ( foreach
        (wZ :: List Entry)
        (thZ :: Thin)
        (slZ1 :: List CloseItem)
        (slZ2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (RetZeroCtx d cbs i g) (VSCoer : mctxOutLoc) w0 wZ thZ slZ1 slZ2 ->
      ClosingPair sig (RetZeroCtx d cbs i g) w0 wZ thZ slZ1 slZ2 ->
      FundTermRes
        sig
        wZ
        (actTyThin thZ Zero slZ1 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actTyThin thZ Zero slZ2 (shiftTyN (Succ (lamsLen Zero cbs)) rB))
        (actUThin thZ Zero (eraseCloseSub slZ1) (eraseE z))
        (actUThin thZ Zero (eraseCloseSub slZ2) (eraseE z))
    ) ->
    ( foreach
        (wS :: List Entry)
        (thS :: Thin)
        (slS1 :: List CloseItem)
        (slS2 :: List CloseItem)
        (mctxOutLoc :: ModeCtx) ->
      mctxTel :~: appendModeCtx mctxOutLoc (coerModeCtx w0) ->
      CPModeOk sig (RetSuccCtx d cbs i rB g) (stIh : VSCoer : modeOfGround tm : mctxOutLoc) w0 wS thS slS1 slS2 ->
      ClosingPair sig (RetSuccCtx d cbs i rB g) w0 wS thS slS1 slS2 ->
      FundTermRes
        sig
        wS
        (actTyThin thS Zero slS1 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actTyThin thS Zero slS2 (shiftTyN (Succ (Succ (Succ (lamsLen Zero cbs)))) rB))
        (actUThin thS Zero (eraseCloseSub slS1) (eraseE s))
        (actUThin thS Zero (eraseCloseSub slS2) (eraseE s))
    ) ->
    SemRel
        sig
        w
        (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) (natValue d n))
        (UApp (actUThin th Zero (eraseCloseSub sl1) (eraseE (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s))) (eraseE (natValue d n)))
        (UApp (actUThin th Zero (eraseCloseSub sl2) (eraseE (natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s))) (eraseE (natValue d n)))
fixNatRLoop sig w0 g mctx d a tm vis mp cbs rB q i co r z tm2 vis2 mp2 a2 s mpA w th sl1 sl2 n lk dF ftel tbkIh nsRB hkPi fi fco ok cp coFn zFn sFn =
    let fw = closingPairWorld sig w0 cp
        cc = worldCoerCtx fw
        decl = GroundNatDecl lk
        fixE = natFixR d a tm vis mp (telLift Zero cbs) q i co r z tm2 vis2 mp2 a2 s
        df1 = closeSubTy sig g w0 w th sl1 fixE (closingPairLeft cp) dF
        df2 = closeSubTy sig g w0 w th sl2 fixE (closingPairRight cp) dF
        cf1 :: ClosedU (actUThin th Zero (eraseCloseSub sl1) (eraseE fixE))
        cf1 = case eraseActEThin th Zero sl1 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl1 fixE) cc df1
        cf2 :: ClosedU (actUThin th Zero (eraseCloseSub sl2) (eraseE fixE))
        cf2 = case eraseActEThin th Zero sl2 fixE of Refl -> coerCtxClosedTy sig w (actEThin th Zero sl2 fixE) cc df2
        uF1 = actUThin th Zero (eraseCloseSub sl1) (eraseE fixE)
        uF2 = actUThin th Zero (eraseCloseSub sl2) (eraseE fixE)
        xE = natValue d n
        xU = eraseE xE
        cxU = natValueClosed d n
        hkD = natDeclHasKind lk :: HasKind sig w (TCon d) KType
        dx = groundValueInWorld sig w d xE fw decl (NatValue n)
        erX = ERelRet (TCon d) (TCon d) xE xE Refl Refl hkD hkD dx dx (tyEqRefl sig w (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement xE decl (NatValue n) StarRefl StarRefl)))
        bsL = telLift Zero cbs
        lenN = lamsLen Zero cbs
        unfoldedCase =
            ECaseR
                (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) q)
                i
                (EVar lenN)
                (substCo (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) co)
                (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) r)
                [ ECoLam i (TPro d Zero [] []) z
                , ELamR
                    tm2
                    vis2
                    (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) mp2)
                    (substTy (Succ lenN) (termRepl (shiftEN (Succ lenN) fixE)) a2)
                    ( ECoLam
                        (shiftTy Zero i)
                        (TPro d (Succ Zero) [] [TVar Zero])
                        (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero)))) s)
                    )
                ]
        unrollFix ::
            foreach (us :: List U) ->
            ParNomStar
                sig
                (UApp (actUThin th Zero us (eraseE fixE)) xU)
                (actUThin th Zero (xU : us) (eraseE (lamsE bsL unfoldedCase)))
        unrollFix us =
            let lamBody = eraseE (ELamR tm vis mp (TCon d) (lamsE (shiftLamBs (Succ Zero) bsL) (natCaseR d (lamsLen Zero bsL) q i co r z tm2 vis2 mp2 a2 s)))
                eqUnfold ::
                    actUThin th Zero us (substU Zero (eraseE fixE) lamBody)
                        :~: ULam (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase)))
                eqUnfold =
                    case lamsLenTelLift Zero Zero cbs of
                        Refl -> case eraseUnfoldNatFixR d fixE tm vis mp bsL q i co r z tm2 vis2 mp2 a2 s of
                            Refl -> actUThinLam th Zero us (eraseE (lamsE bsL unfoldedCase))
             in case actUThinFix th Zero us lamBody of
                    Refl -> case actUThinSubstZero th Zero us (eraseE fixE) lamBody of
                        Refl -> case eqUnfold of
                            Refl ->
                                starTrans
                                    (parNomStarAppLeft xU (parNomStarUnroll (actUThin th (Succ Zero) us lamBody)))
                                    (parNomStarBeta (actUThin th (Succ Zero) us (eraseE (lamsE bsL unfoldedCase))) xU)
     in case actEntryThinRet th Zero sl1 (TCon d) of
            Refl -> case actEntryThinRet th Zero sl2 (TCon d) of
                Refl -> case actTyThinCon th Zero sl1 d of
                    Refl -> case actTyThinCon th Zero sl2 d of
                        Refl -> case actTyThinConsInstTm th xE sl1 (arrsTy cbs rB) of
                            Refl ->
                                let cpX = CPCons (ERet (TCon d)) cp erX
                                    okX = CPModeGroundRet decl Refl ok
                                 in stripTelFix
                                        @mctxTel
                                        sig
                                        (ERet (TCon d) : g)
                                        (modeOfGround tm : mctx)
                                        w0
                                        rB
                                        w
                                        th
                                        (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : sl1)
                                        (MkCloseItem (RANom (CoRefl unitBody)) (natValue d n) : sl2)
                                        []
                                        []
                                        Zero
                                        Zero
                                        cbs
                                        (ERet (TCon d) : g)
                                        (modeOfGround tm : mctx)
                                        []
                                        []
                                        (UApp uF1 xU)
                                        (UApp uF2 xU)
                                        unfoldedCase
                                        (SUApp cf1 cxU)
                                        (SUApp cf2 cxU)
                                        okX
                                        cpX
                                        SLCZero
                                        SLCZero
                                        SLCZero
                                        SLCZero
                                        okX
                                        cpX
                                        ftel
                                        (unrollFix (eraseCloseSub sl1))
                                        (unrollFix (eraseCloseSub sl2))
                                        ( \wFin thFin preFin1 preFin2 mctxOutLoc uFin1 uFin2 eqOut wwFin _ _ slcFin1 slcFin2 okFin cpFin redFin1 redFin2 ->
                                            let fwFin = worldWkTarget sig w fw wwFin
                                                ccFin = worldCoerCtx fwFin
                                                thAll = appendThin th thFin
                                                gTel = telCtx bsL (ERet (TCon d) : g)
                                             in case shiftCloseItemUnitNat1 thFin d n of
                                                    Refl -> case liftThinNZero thFin of
                                                        Refl -> case telCtxAppend bsL (ERet (TCon d) : g) w0 of
                                                            Refl -> case eqOut of
                                                                Refl -> case n of
                                                                    Zero ->
                                                                        case closedKindActThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (CKTy CTCon) of
                                                                            Refl -> case closedKindActThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) (CKTy CTCon) of
                                                                                Refl -> case actTyThinLookupNat thAll lenN preFin1 d Zero (shiftCloseSubThin thFin sl1) slcFin1 of
                                                                                    Refl -> case actTyThinLookupNat thAll lenN preFin2 d Zero (shiftCloseSubThin thFin sl2) slcFin2 of
                                                                                        Refl ->
                                                                                            let subFin1 = toIrrelCloseSub (closingPairLeft cpFin)
                                                                                                subFin2 = toIrrelCloseSub (closingPairRight cpFin)
                                                                                                hki1 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) i subFin1 (fHasKindToHasKind fi)
                                                                                                hki2 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i subFin2 (fHasKindToHasKind fi)
                                                                                                dc1 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co (closingPairLeft cpFin) (fCoHasToCoHas fco)
                                                                                                dc2 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co (closingPairRight cpFin) (fCoHasToCoHas fco)
                                                                                                eqI12 = lemmaKMasked sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i ccFin subFin1 subFin2 (cpModeToJoinMask sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) okFin cpFin) fi
                                                                                                eqICo1 = coFn wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) mctxOutLoc Refl okFin cpFin
                                                                                                hkZero = reflectKind sig wFin (natValue d Zero) (groundValueInCoer sig wFin d (natValue d Zero) ccFin decl (NatValue Zero)) (liftedResult (KCon lk))
                                                                                                erCo =
                                                                                                    ERelCoer
                                                                                                        (actTyThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) i)
                                                                                                        (TPro d Zero [] [])
                                                                                                        (actTyThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i)
                                                                                                        (TPro d Zero [] [])
                                                                                                        (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)
                                                                                                        (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co)
                                                                                                        hki1
                                                                                                        hkZero
                                                                                                        hki2
                                                                                                        hkZero
                                                                                                        dc1
                                                                                                        dc2
                                                                                                        eqI12
                                                                                                        (tyEqRefl sig wFin (TPro d Zero [] []))
                                                                                                        eqICo1
                                                                                                altsU = [ULam (eraseE z), ULam (ULam (eraseE (substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero)))) s)))]
                                                                                             in case actEntryThinCoer thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) i (TPro d Zero [] []) of
                                                                                                    Refl -> case actEntryThinCoer thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) i (TPro d Zero [] []) of
                                                                                                        Refl -> case actTyThinProNil thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) d Zero of
                                                                                                            Refl -> case actTyThinProNil thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) d Zero of
                                                                                                                Refl ->
                                                                                                                    let cpZ = CPCons (ECoer i (TPro d Zero [] [])) cpFin erCo
                                                                                                                     in case actUThinCaseR thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (UVar lenN) altsU of
                                                                                                                            Refl -> case actUThinCaseR thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (UVar lenN) altsU of
                                                                                                                                Refl -> case eraseCloseSubAppend preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1) of
                                                                                                                                    Refl -> case eraseCloseSubAppend preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2) of
                                                                                                                                        Refl -> case actUThinFixScrut thAll lenN preFin1 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl1) slcFin1 cxU of
                                                                                                                                            Refl -> case actUThinFixScrut thAll lenN preFin2 (UCon (Succ d) Zero []) (shiftCloseSubThin thFin sl2) slcFin2 cxU of
                                                                                                                                                Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z) of
                                                                                                                                                    Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z) of
                                                                                                                                                        Refl ->
                                                                                                                                                            let redZ1 =
                                                                                                                                                                    starTrans
                                                                                                                                                                        redFin1
                                                                                                                                                                        ( starTrans
                                                                                                                                                                            (parNomStarCaseRNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) altsU) StarRefl)
                                                                                                                                                                            (parNomStarBeta @sig (actUThin thAll (Succ Zero) (eraseCloseSub (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z)) UBulletU)
                                                                                                                                                                        )
                                                                                                                                                                redZ2 =
                                                                                                                                                                    starTrans
                                                                                                                                                                        redFin2
                                                                                                                                                                        ( starTrans
                                                                                                                                                                            (parNomStarCaseRNullary (Succ d) Zero (actUsThin thAll Zero (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) altsU) StarRefl)
                                                                                                                                                                            (parNomStarBeta @sig (actUThin thAll (Succ Zero) (eraseCloseSub (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z)) UBulletU)
                                                                                                                                                                        )
                                                                                                                                                             in case zFn
                                                                                                                                                                    wFin
                                                                                                                                                                    thAll
                                                                                                                                                                    (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))
                                                                                                                                                                    (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))
                                                                                                                                                                    mctxOutLoc
                                                                                                                                                                    Refl
                                                                                                                                                                    (CPModeCoer okFin)
                                                                                                                                                                    cpZ of
                                                                                                                                                                    MkFundTermRes _ _ _ srZ ->
                                                                                                                                                                        case actTyThinShiftN thAll (Succ lenN) (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : preFin1) (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1) rB (SLCSucc slcFin1) of
                                                                                                                                                                            Refl -> case actTyThinWk th thFin Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : sl1) rB of
                                                                                                                                                                                Refl ->
                                                                                                                                                                                    semRelExpandBoth
                                                                                                                                                                                        sig
                                                                                                                                                                                        wFin
                                                                                                                                                                                        (shiftTyThin thFin (actTyThin th Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : sl1) rB))
                                                                                                                                                                                        uFin1
                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl1))) (eraseE z))
                                                                                                                                                                                        uFin2
                                                                                                                                                                                        (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d Zero) : shiftCloseSubThin thFin sl2))) (eraseE z))
                                                                                                                                                                                        redZ1
                                                                                                                                                                                        redZ2
                                                                                                                                                                                        srZ
                                                                    Succ predN ->
                                                                        case closedKindActThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (CKTy CTCon) of
                                                                            Refl -> case closedKindActThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (CKTy CTCon) of
                                                                                Refl -> case actTyThinLookupNat thAll lenN preFin1 d (Succ predN) (shiftCloseSubThin thFin sl1) slcFin1 of
                                                                                    Refl -> case actTyThinLookupNat thAll lenN preFin2 d (Succ predN) (shiftCloseSubThin thFin sl2) slcFin2 of
                                                                                        Refl ->
                                                                                            let predE = natValue d predN
                                                                                                predU = eraseE predE
                                                                                             in let subFin1 = toIrrelCloseSub (closingPairLeft cpFin)
                                                                                                    subFin2 = toIrrelCloseSub (closingPairRight cpFin)
                                                                                                    hki1 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) i subFin1 (fHasKindToHasKind fi)
                                                                                                    hki2 = closeSubKind sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i subFin2 (fHasKindToHasKind fi)
                                                                                                    dc1 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co (closingPairLeft cpFin) (fCoHasToCoHas fco)
                                                                                                    dc2 = closeSubCo sig gTel w0 wFin thAll (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co (closingPairRight cpFin) (fCoHasToCoHas fco)
                                                                                                    eqI12 = lemmaKMasked sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i ccFin subFin1 subFin2 (cpModeToJoinMask sig gTel mctxOutLoc w0 wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) okFin cpFin) fi
                                                                                                    eqICo1 = coFn wFin thAll (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) mctxOutLoc Refl okFin cpFin
                                                                                                    ihSR0 = fixNatRLoop @m @mctxTel @stIh sig w0 g mctx d a tm vis mp cbs rB q i co r z tm2 vis2 mp2 a2 s mpA w th sl1 sl2 predN lk dF ftel tbkIh nsRB hkPi fi fco ok cp coFn zFn sFn
                                                                                                    ihSR = semRelWk sig w wFin thFin (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) (natValue d predN)) (UApp uF1 (eraseE (natValue d predN))) (UApp uF2 (eraseE (natValue d predN))) fw wwFin ihSR0
                                                                                                    hkDFin = natDeclHasKind lk :: HasKind sig wFin (TCon d) KType
                                                                                                    dPred = groundValueInWorld sig wFin d predE fwFin decl (NatValue predN)
                                                                                                    erPred = ERelRet (TCon d) (TCon d) predE predE Refl Refl hkDFin hkDFin dPred dPred (tyEqRefl sig wFin (TCon d)) (MkSemRel (ShCon d) Refl (SRGround (GroundSettlement predE decl (NatValue predN) StarRefl StarRefl)))
                                                                                                    hkSucc = reflectKind sig wFin (natValue d (Succ predN)) (groundValueInCoer sig wFin d (natValue d (Succ predN)) ccFin decl (NatValue (Succ predN))) (liftedResult (KCon lk))
                                                                                                    erCo =
                                                                                                        ERelCoer
                                                                                                            (actTyThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) i)
                                                                                                            (TPro d (Succ Zero) [] [reflect predE])
                                                                                                            (actTyThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i)
                                                                                                            (TPro d (Succ Zero) [] [reflect predE])
                                                                                                            (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)
                                                                                                            (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)
                                                                                                            hki1
                                                                                                            hkSucc
                                                                                                            hki2
                                                                                                            hkSucc
                                                                                                            dc1
                                                                                                            dc2
                                                                                                            eqI12
                                                                                                            (tyEqRefl sig wFin (TPro d (Succ Zero) [] [reflect predE]))
                                                                                                            eqICo1
                                                                                                    wkFin = worldWkToCoerWk wwFin
                                                                                                    df1Fin = coerWkTy sig w (actEThin th Zero sl1 fixE) wkFin df1
                                                                                                    df2Fin = coerWkTy sig w (actEThin th Zero sl2 fixE) wkFin df2
                                                                                                    ihE1 = EApp (shiftEThin thFin (actEThin th Zero sl1 fixE)) predE
                                                                                                    ihE2 = EApp (shiftEThin thFin (actEThin th Zero sl2 fixE)) predE
                                                                                                    ihTy1 = shiftTyThin thFin (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE)
                                                                                                    ihTy2 = shiftTyThin thFin (instTm (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE)
                                                                                                    sub1Base = toIrrelCloseSub (closingPairLeft cp)
                                                                                                    sub2Base = toIrrelCloseSub (closingPairRight cp)
                                                                                                    retIhTerm = shiftTy Zero (instTm (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero))
                                                                                                    retIhCancel ::
                                                                                                        foreach (sl0 :: List CloseItem) (pre0 :: List CloseItem) (coItem0 :: CloseItem) ->
                                                                                                        SameLenClose lenN pre0 ->
                                                                                                        actTyThin thAll Zero (coItem0 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) retIhTerm
                                                                                                            :~: shiftTyThin thFin (instTm (actTyThin th (Succ Zero) sl0 (arrsTy cbs rB)) predE)
                                                                                                    retIhCancel sl0 pre0 coItem0 slc0 =
                                                                                                        case actTyThinConsShiftLocal thAll coItem0 (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) (instTm (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero)) of
                                                                                                            Refl -> case actTyThinInstTm thAll (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) (shiftIhTy (Succ (Succ lenN)) (arrsTy cbs rB)) (EVar Zero) of
                                                                                                                Refl -> case actEThinConsVarZeroLocal thAll predE (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0)) of
                                                                                                                    Refl -> case appendCloseAssoc pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl0) of
                                                                                                                        Refl -> case actTyThinShiftIhTy thAll (Succ (Succ lenN)) (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl0) (arrsTy cbs rB) (SLCSucc (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slc0)) of
                                                                                                                            Refl -> case actTyThinWk th thFin (Succ Zero) sl0 (arrsTy cbs rB) of
                                                                                                                                Refl -> case liftThinNSucc Zero thFin of
                                                                                                                                    Refl -> case shiftTyThinInstTm thFin (actTyThin th (Succ Zero) sl0 (arrsTy cbs rB)) predE of
                                                                                                                                        Refl -> case shiftEThinNatValue thFin d predN of Refl -> Refl
                                                                                                    sStepBody = substE Zero (termRepl (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero)))) s
                                                                                                    redSucc ::
                                                                                                        foreach (sl0 :: List CloseItem) (pre0 :: List CloseItem) (coItem0 :: CloseItem) (u0 :: U) (uF0 :: U) (ihE0 :: Expr) ->
                                                                                                        SameLenClose lenN pre0 ->
                                                                                                        ClosedU uF0 ->
                                                                                                        uF0 :~: actUThin th Zero (eraseCloseSub sl0) (eraseE fixE) ->
                                                                                                        eraseE ihE0 :~: UApp uF0 predU ->
                                                                                                        eraseCloseSub [coItem0] :~: [UBulletU] ->
                                                                                                        ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE unfoldedCase)) ->
                                                                                                        ParNomStar sig u0 (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE0 : coItem0 : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE s))
                                                                                                    redSucc sl0 pre0 coItem0 u0 uF0 ihE0 slc0 cuF0 eqUF eqIh eqCoU redU =
                                                                                                        let altsU = [ULam (eraseE z), ULam (ULam (eraseE sStepBody))]
                                                                                                         in case eqCoU of
                                                                                                                Refl -> case actUThinCaseR thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UVar lenN) altsU of
                                                                                                                    Refl -> case eraseCloseSubAppend pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0) of
                                                                                                                        Refl -> case actUThinFixScrut thAll lenN pre0 (UCon (Succ d) (Succ Zero) [predU]) (shiftCloseSubThin thFin sl0) slc0 cxU of
                                                                                                                            Refl -> case actUThinLam thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (ULam (eraseE sStepBody)) of
                                                                                                                                Refl -> case actUThinLam thAll (Succ Zero) (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody) of
                                                                                                                                    Refl -> case actUThinLam thAll Zero (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody) of
                                                                                                                                        Refl -> case eraseSubstE Zero (RANom (CoRefl unitBody)) (EApp (shiftEN (Succ (Succ (Succ lenN))) fixE) (EVar (Succ Zero))) s of
                                                                                                                                            Refl -> case actUThinSubstZero thAll Zero (UBulletU : predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UApp (eraseE (shiftEN (Succ (Succ (Succ lenN))) fixE)) (UVar (Succ Zero))) (eraseE s) of
                                                                                                                                                Refl -> case actUThinApp thAll Zero (UBulletU : predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE (shiftEN (Succ (Succ (Succ lenN))) fixE)) (UVar (Succ Zero)) of
                                                                                                                                                    Refl -> case eraseShiftEN (Succ (Succ (Succ lenN))) fixE of
                                                                                                                                                        Refl -> case appendCloseAssoc pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))] (shiftCloseSubThin thFin sl0) of
                                                                                                                                                            Refl -> case eraseCloseSubAppend (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))]) (shiftCloseSubThin thFin sl0) of
                                                                                                                                                                Refl -> case actUThinShiftUN thAll (Succ (Succ (Succ lenN))) (UBulletU : predU : eraseCloseSub (appendClose pre0 [MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))])) (eraseCloseSub (shiftCloseSubThin thFin sl0)) (eraseE fixE) (SLUSucc (SLUSucc (sameLenCloseErase (sameLenCloseSnoc (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN))) slc0)))) of
                                                                                                                                                                    Refl -> case actUThinWkErase th thFin Zero sl0 fixE of
                                                                                                                                                                        Refl -> case eqUF of
                                                                                                                                                                            Refl -> case shiftUThinClosed thFin uF0 cuF0 of
                                                                                                                                                                                Refl -> case actUThinConsShift thAll UBulletU (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (UVar Zero) of
                                                                                                                                                                                    Refl -> case actUThinShiftVarZero thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) of
                                                                                                                                                                                        Refl -> case eqIh of
                                                                                                                                                                                            Refl ->
                                                                                                                                                                                                starTrans
                                                                                                                                                                                                    redU
                                                                                                                                                                                                    ( starTrans
                                                                                                                                                                                                        (parNomStarCaseRUnary (Succ d) (Succ Zero) predU (actUsThin thAll Zero (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) altsU) StarRefl)
                                                                                                                                                                                                        ( starTrans
                                                                                                                                                                                                            (parNomStarAppLeft UBulletU (parNomStarBeta @sig (ULam (actUThin thAll (Succ (Succ Zero)) (eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody))) predU))
                                                                                                                                                                                                            (parNomStarBeta @sig (actUThin thAll (Succ Zero) (predU : eraseCloseSub (appendClose pre0 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl0))) (eraseE sStepBody)) UBulletU)
                                                                                                                                                                                                        )
                                                                                                                                                                                                    )
                                                                                                 in case hkPi of
                                                                                                        FKPi _ _ _ _ fbPi ->
                                                                                                            case actEntryThinRet thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (TCon d) of
                                                                                                                Refl -> case actEntryThinRet thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (TCon d) of
                                                                                                                    Refl -> case actTyThinCon thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) d of
                                                                                                                        Refl -> case actTyThinCon thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) d of
                                                                                                                            Refl -> case actEntryThinCoer thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) of
                                                                                                                                Refl -> case actEntryThinCoer thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) of
                                                                                                                                    Refl -> case actTyThinConsShiftLocal thAll (MkCloseItem (RANom (CoRefl unitBody)) predE) (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) i of
                                                                                                                                        Refl -> case actTyThinConsShiftLocal thAll (MkCloseItem (RANom (CoRefl unitBody)) predE) (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) i of
                                                                                                                                            Refl -> case actTyThinProOne thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) d (Succ Zero) (TVar Zero) of
                                                                                                                                                Refl -> case actTyThinProOne thAll Zero (MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) d (Succ Zero) (TVar Zero) of
                                                                                                                                                    Refl -> case actTyThinLookupNat thAll Zero [] d predN (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) SLCZero of
                                                                                                                                                        Refl -> case actTyThinLookupNat thAll Zero [] d predN (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) SLCZero of
                                                                                                                                                            Refl -> case actTyThinPi th Zero sl1 tm vis mpA (TCon d) (arrsTy cbs rB) of
                                                                                                                                                                Refl -> case actTyThinPi th Zero sl2 tm vis mpA (TCon d) (arrsTy cbs rB) of
                                                                                                                                                                    Refl -> case shiftTyThinPiLocal thFin tm vis (actTyThin th Zero sl1 mpA) (TCon d) (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) of
                                                                                                                                                                        Refl -> case shiftTyThinPiLocal thFin tm vis (actTyThin th Zero sl2 mpA) (TCon d) (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) of
                                                                                                                                                                            Refl -> case shiftTyThinConLocal thFin d of
                                                                                                                                                                                Refl -> case shiftTyThinInstTm thFin (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE of
                                                                                                                                                                                    Refl -> case shiftTyThinInstTm thFin (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE of
                                                                                                                                                                                        Refl -> case shiftEThinNatValue thFin d predN of
                                                                                                                                                                                            Refl -> case actTyThinConsInstTm th predE sl1 (arrsTy cbs rB) of
                                                                                                                                                                                                Refl -> case actTyThinConsInstTm th predE sl2 (arrsTy cbs rB) of
                                                                                                                                                                                                    Refl -> case eraseActEThin th Zero sl1 fixE of
                                                                                                                                                                                                        Refl -> case eraseActEThin th Zero sl2 fixE of
                                                                                                                                                                                                            Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl1 fixE) cf1 of
                                                                                                                                                                                                                Refl -> case eraseShiftEThinClosed thFin (actEThin th Zero sl2 fixE) cf2 of
                                                                                                                                                                                                                    Refl -> case rdepModeOfGround tm of
                                                                                                                                                                                                                        Refl ->
                                                                                                                                                                                                                            let cpPred = CPCons (ERet (TCon d)) cpFin erPred
                                                                                                                                                                                                                                cpCo = CPCons (ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero])) cpPred erCo
                                                                                                                                                                                                                                dIh1 = TyAppR df1Fin dPred
                                                                                                                                                                                                                                dIh2 = TyAppR df2Fin dPred
                                                                                                                                                                                                                                subPred1 = CSCons (Is (ERet (TCon d))) sub1Base (CHRet (Is predE) Refl (toIrrel (groundValueInWorld sig w d predE fw decl (NatValue predN))))
                                                                                                                                                                                                                                subPred2 = CSCons (Is (ERet (TCon d))) sub2Base (CHRet (Is predE) Refl (toIrrel (groundValueInWorld sig w d predE fw decl (NatValue predN))))
                                                                                                                                                                                                                                hkPred1 = coerWkKindType sig w (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE) thFin wkFin (closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl1) (arrsTy cbs rB) subPred1 (fHasKindToHasKind fbPi))
                                                                                                                                                                                                                                hkPred2 = coerWkKindType sig w (instTm (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE) thFin wkFin (closeSubKindType sig (ERet (TCon d) : g) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl2) (arrsTy cbs rB) subPred2 (fHasKindToHasKind fbPi))
                                                                                                                                                                                                                                jPred = JAMTrue joinNomRefl (cpModeToJoinMask sig g mctx w0 w th sl1 sl2 ok cp)
                                                                                                                                                                                                                                eqPred12 = tyEqWk sig w wFin thFin (instTm (actTyThin th (Succ Zero) sl1 (arrsTy cbs rB)) predE) (instTm (actTyThin th (Succ Zero) sl2 (arrsTy cbs rB)) predE) cc wkFin (lemmaKMasked sig (ERet (TCon d) : g) (modeOfGround tm : mctx) w0 w th (MkCloseItem (RANom (CoRefl unitBody)) predE : sl1) (MkCloseItem (RANom (CoRefl unitBody)) predE : sl2) (arrsTy cbs rB) cc subPred1 subPred2 jPred fbPi)
                                                                                                                                                                                                                                erIh =
                                                                                                                                                                                                                                    ERelTerm
                                                                                                                                                                                                                                        ihTy1
                                                                                                                                                                                                                                        ihTy2
                                                                                                                                                                                                                                        ihE1
                                                                                                                                                                                                                                        ihE2
                                                                                                                                                                                                                                        (semRelNotSize ihTy1 ihSR)
                                                                                                                                                                                                                                        (tyEqNotSize ihTy1 ihTy2 eqPred12 ihSR)
                                                                                                                                                                                                                                        hkPred1
                                                                                                                                                                                                                                        hkPred2
                                                                                                                                                                                                                                        dIh1
                                                                                                                                                                                                                                        dIh2
                                                                                                                                                                                                                                        eqPred12
                                                                                                                                                                                                                                        ihSR
                                                                                                                                                                                                                             in case retIhCancel sl1 preFin1 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody)) slcFin1 of
                                                                                                                                                                                                                                    Refl -> case retIhCancel sl2 preFin2 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody)) slcFin2 of
                                                                                                                                                                                                                                        Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) retIhTerm of
                                                                                                                                                                                                                                            Refl -> case actEntryThinTerm thAll Zero (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) retIhTerm of
                                                                                                                                                                                                                                                Refl ->
                                                                                                                                                                                                                                                    let cpIh = CPCons (ETerm retIhTerm) cpCo erIh
                                                                                                                                                                                                                                                     in case tbkStatus tbkIh of
                                                                                                                                                                                                                                                            Is stIhVal ->
                                                                                                                                                                                                                                                                let okIh = mkCPModeFromTBK sig ModeP retIhTerm stIhVal (ECoer (shiftTy Zero i) (TPro d (Succ Zero) [] [TVar Zero]) : ERet (TCon d) : telCtx (telLift Zero cbs) (ERet (TCon d) : g)) (VSCoer : modeOfGround tm : mctxOutLoc) w0 wFin thAll (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) ihE1 ihE2 tbkIh erIh (CPModeCoer (CPModeGroundRet decl Refl okFin))
                                                                                                                                                                                                                                                                    redS1 = redSucc sl1 preFin1 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody)) uFin1 uF1 ihE1 slcFin1 cf1 Refl Refl Refl redFin1
                                                                                                                                                                                                                                                                    redS2 = redSucc sl2 preFin2 (MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody)) uFin2 uF2 ihE2 slcFin2 cf2 Refl Refl Refl redFin2
                                                                                                                                                                                                                                                                 in case sFn
                                                                                                                                                                                                                                                                        wFin
                                                                                                                                                                                                                                                                        thAll
                                                                                                                                                                                                                                                                        (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))
                                                                                                                                                                                                                                                                        (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))
                                                                                                                                                                                                                                                                        mctxOutLoc
                                                                                                                                                                                                                                                                        Refl
                                                                                                                                                                                                                                                                        okIh
                                                                                                                                                                                                                                                                        cpIh of
                                                                                                                                                                                                                                                                        MkFundTermRes _ _ _ srS ->
                                                                                                                                                                                                                                                                            case actTyThinShiftN thAll (Succ (Succ (Succ lenN))) (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : preFin1) (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1) rB (SLCSucc (SLCSucc (SLCSucc slcFin1))) of
                                                                                                                                                                                                                                                                                Refl -> case actTyThinWk th thFin Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : sl1) rB of
                                                                                                                                                                                                                                                                                    Refl ->
                                                                                                                                                                                                                                                                                        semRelExpandBoth
                                                                                                                                                                                                                                                                                            sig
                                                                                                                                                                                                                                                                                            wFin
                                                                                                                                                                                                                                                                                            (shiftTyThin thFin (actTyThin th Zero (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : sl1) rB))
                                                                                                                                                                                                                                                                                            uFin1
                                                                                                                                                                                                                                                                                            (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE1 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin1 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl1))) (eraseE s))
                                                                                                                                                                                                                                                                                            uFin2
                                                                                                                                                                                                                                                                                            (actUThin thAll Zero (eraseCloseSub (MkCloseItem (RANom (CoRefl unitBody)) ihE2 : MkCloseItem (RANom (actCoThin thAll Zero (appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2)) co)) (ETy unitBody) : MkCloseItem (RANom (CoRefl unitBody)) predE : appendClose preFin2 (MkCloseItem (RANom (CoRefl unitBody)) (natValue d (Succ predN)) : shiftCloseSubThin thFin sl2))) (eraseE s))
                                                                                                                                                                                                                                                                                            redS1
                                                                                                                                                                                                                                                                                            redS2
                                                                                                                                                                                                                                                                                            srS
                                        )
  where
    shiftTyThinPiLocal :: foreach (th0 :: Thin) (tm0 :: TermMode) (vis0 :: RetVis) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) -> shiftTyThin th0 (TPi tm0 vis0 mp0 a0 b0) :~: TPi tm0 vis0 (shiftTyThin th0 mp0) (shiftTyThin th0 a0) (shiftTyThin (liftThin th0) b0)
    shiftTyThinPiLocal [] _ _ _ _ _ = Refl
    shiftTyThinPiLocal (c0 : cs) tm0 vis0 mp0 a0 b0 = shiftTyThinPiLocal cs tm0 vis0 (shiftTy c0 mp0) (shiftTy c0 a0) (shiftTy (Succ c0) b0)
    shiftTyThinConLocal :: foreach (th0 :: Thin) (d0 :: Nat) -> shiftTyThin th0 (TCon d0) :~: TCon d0
    shiftTyThinConLocal [] _ = Refl
    shiftTyThinConLocal (_ : cs) d0 = shiftTyThinConLocal cs d0
    actEThinConsVarZeroLocal :: foreach (th0 :: Thin) (e0 :: Expr) (sl0 :: List CloseItem) -> actEThin th0 Zero (MkCloseItem (RANom (CoRefl unitBody)) e0 : sl0) (EVar Zero) :~: e0
    actEThinConsVarZeroLocal th0 _ sl0 = case actEThinVarZeroLocal th0 Zero sl0 of Refl -> Refl
    actEThinVarZeroLocal :: foreach (th0 :: Thin) (c0 :: Nat) (sl0 :: List CloseItem) -> actEThin th0 (Succ c0) sl0 (EVar Zero) :~: EVar Zero
    actEThinVarZeroLocal th0 c0 [] = go c0 th0
      where
        go :: foreach (c1 :: Nat) (th1 :: Thin) -> shiftEThin (liftThinN (Succ c1) th1) (EVar Zero) :~: EVar Zero
        go _ [] = Refl
        go c1 (k : ks) = case liftThinNConsTop (Succ c1) k ks of Refl -> go c1 ks
    actEThinVarZeroLocal th0 c0 (_ : rest) = case actEThinVarZeroLocal th0 (Succ c0) rest of Refl -> Refl

{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Standalone bridge between the active unified 'LogicalModeOk' pipeline
("DHCore.Dep.Logical.ModeFundamental") and the minimal standalone reference
judgment 'LogicalHasType' ("DHCore.Dep.Logical.Typing").

This module sits outside the active normalization, consistency, and adjoint
checking pipelines so that "DHCore.Dep.Logical.Typing" remains a clean
self-contained reference without coupling into active proof modules.

See Note [Standalone bridge between LogicalModeOk and LogicalHasType].
-}
module DHCore.Dep.Logical.TypingBridge (
    slotsStratToLogicalSlots,
    altArmStratToLogicalHasType,
    altsStratToLogicalAlts,
    altRArmStratToLogicalHasType,
    altsRStratToLogicalAltsR,
    litBranchesStratToLogical,
    stratToLogicalHasType,
    logicalModeOkToLogicalHasType,
    logicalHasTypeToLogicalModeOkClosed,
) where

import DHCore.Dep.AppendixC.Determinacy (CoEndsEq (..), coUnique, rcoUnique)
import DHCore.Dep.Context (Is (..), Is2 (..), applyArgsSplit, tConSpineConApp, typeOfD)
import DHCore.Dep.Logical.ModeFundamental (
    AltArmStratOk (..),
    AltRArmStratOk (..),
    AltsRStratOk (..),
    AltsStratOk (..),
    LitBranchesStratOk (..),
    LogicalModeOk (..),
    SlotsStratOk (..),
    StratSideOk (..),
    altArmStratTyEq,
    altRArmStratTyEq,
    checkLogicalModeOkClosed,
    stratSideTyEq,
 )
import DHCore.Dep.Logical.NbE (tConAppAbsurd)
import DHCore.Dep.Logical.Typing (
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    LogicalLitBranches (..),
    LogicalSlotsOk (..),
    logicalToHasType,
 )
import DHCore.Dep.Logical.Universe (Level (..), LogicalKind (..))
import DHCore.Dep.Meta (lookupUnique)
import DHCore.Dep.Sig (
    AlgDecl (..),
    AlgEq (..),
    FieldsOf (..),
    Lookup (..),
    LookupAlg (..),
    Sig,
    lookupAlgInd,
    lookupAlgUnique,
 )
import DHCore.Dep.Step (Eq2 (..))
import DHCore.Dep.Syntax (Expr (..), Kind (..), Ty (..), tConApp (..))
import DHCore.Dep.Typing (
    AltsOk,
    AltsOkM (..),
    AltsROk,
    AltsROkM (..),
    Entry (..),
    HasType,
    HasTypeM (..),
    LitBranches,
    LitBranchesM (..),
    SlotsOk,
    SlotsOkM (..),
 )
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Standalone bridge between LogicalModeOk and LogicalHasType]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The active normalization and consistency pipeline runs directly over
'LogicalModeOk' ('HasType' + 'ModeSideOk ModeL' + 'StratSideOk') in
"DHCore.Dep.Logical.ModeFundamental", "DHCore.Dep.Logical.Consistency", and
"DHCore.Dep.Adjoint.Check", with zero dependency on "DHCore.Dep.Logical.Typing".

Meanwhile, "DHCore.Dep.Logical.Typing" remains a compact, self-contained
reference presentation of the stratified logical sub-judgment. This module
bridges the two directions outside the active pipeline:

  1. 'logicalModeOkToLogicalHasType' translates every 'EIntAdd'-free and
     suspended-'ModeP'-thunk-free 'LogicalModeOk' derivation structurally into
     'LogicalHasType' (returning 'Nothing' only on 'EIntAdd', 'SSLamProg', and
     'SSLamRProg', which 'LogicalHasType' omits).
  2. 'logicalHasTypeToLogicalModeOkClosed' translates closed 'ModeL',
     'EFix'-free 'LogicalHasType' derivations into 'LogicalModeOk' by
     embedding into 'HasType' via 'logicalToHasType' and running
     'checkLogicalModeOkClosed'.
-}

-- | Extract the retained position index of a list 'Lookup' witness.
lookupIdx :: Lookup xs i x -> Is i
lookupIdx LHere = Is Zero
lookupIdx (LThere l) = case lookupIdx l of Is n -> Is (Succ n)

-- | Uniqueness of 'FieldsOf' for a constructor slot telescope.
fieldsOfUnique :: FieldsOf slots mpis1 fs1 -> FieldsOf slots mpis2 fs2 -> Eq2 mpis1 mpis2 fs1 fs2
fieldsOfUnique FieldsOfNil FieldsOfNil = Eq2 Refl Refl
fieldsOfUnique (FieldsOfCons r1) (FieldsOfCons r2) = case fieldsOfUnique r1 r2 of
    Eq2 Refl Refl -> Eq2 Refl Refl

-- | Injectivity of 'tConApp' in both declaration index and type argument list.
tConAppInj2 ::
    foreach (d1 :: Nat) (ts1 :: List Ty) (d2 :: Nat) (ts2 :: List Ty) ->
    tConApp d1 ts1 :~: tConApp d2 ts2 ->
    Eq2 d1 d2 ts1 ts2
tConAppInj2 d1 ts1 d2 ts2 eq = case tConSpineConApp d1 ts1 of
    Refl -> case tConSpineConApp d2 ts2 of
        Refl -> case eq of Refl -> Eq2 Refl Refl

-- | Translate 'SlotsOk' + 'SlotsStratOk' into 'LogicalSlotsOk'.
slotsStratToLogicalSlots ::
    foreach (sig :: Sig) (g :: List Entry) (es :: List Expr) ->
    SlotsOk sig g slots xs kos es env ->
    SlotsStratOk sig g slots xs kos es env ->
    Maybe (LogicalSlotsOk sig g slots xs kos es env)
slotsStratToLogicalSlots sig g es slotsH slotsS = case slotsS of
    SSlotsNil -> case slotsH of
        SlotsNil -> Just LSlotsNil
    SSlotsExIdx restS -> case slotsH of
        SlotsEx kx restH -> case slotsStratToLogicalSlots sig g es restH restS of
            Nothing -> Nothing
            Just restL -> Just (LSlotsExIdx kx restL)
    SSlotsEq restS -> case slotsH of
        SlotsEq hco restH -> case slotsStratToLogicalSlots sig g es restH restS of
            Nothing -> Nothing
            Just restL -> Just (LSlotsEq hco restL)
    SSlotsEqR restS -> case slotsH of
        SlotsEqR hrco restH -> case slotsStratToLogicalSlots sig g es restH restS of
            Nothing -> Nothing
            Just restL -> Just (LSlotsEqR hrco restL)
    SSlotsPrim se restS -> case es of
        e : es' -> case slotsH of
            SlotsPrim de restH -> case stratToLogicalHasType sig g e de se of
                Nothing -> Nothing
                Just le -> case slotsStratToLogicalSlots sig g es' restH restS of
                    Nothing -> Nothing
                    Just restL -> Just (LSlotsPrim le restL)
    SSlotsField se restS -> case es of
        e : es' -> case slotsH of
            SlotsField de restH -> case stratToLogicalHasType sig g e de se of
                Nothing -> Nothing
                Just le -> case slotsStratToLogicalSlots sig g es' restH restS of
                    Nothing -> Nothing
                    Just restL -> Just (LSlotsField le restL)

-- | Translate a peeled ordinary case arm ('HasType' + 'AltArmStratOk') into 'LogicalHasType'.
altArmStratToLogicalHasType ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) ->
    HasType sig g alt a ->
    AltArmStratOk sig g slots alt a ->
    Maybe (LogicalHasType sig g L0 alt a)
altArmStratToLogicalHasType sig g alt ht s = case s of
    AltStratNil s0 -> stratToLogicalHasType sig g alt ht s0
    AltStratEx lwik kb rest -> case alt of
        ETLam _ k' body -> case ht of
            TyTLam _ _ db -> case altArmStratTyEq db rest of
                Refl -> case altArmStratToLogicalHasType sig (EType k' : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyTLamIdx lwik kb lBody)
    AltStratEq k1 k2 kb rest -> case alt of
        ECoLam l' rt' body -> case ht of
            TyCoLam _ _ _ db -> case altArmStratTyEq db rest of
                Refl -> case altArmStratToLogicalHasType sig (ECoer l' rt' : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyCoLam k1 k2 kb lBody)
    AltStratEqR kb rest -> case alt of
        ECoLamR l' rt' body -> case ht of
            TyCoLamR k1 k2 _ db -> case altArmStratTyEq db rest of
                Refl -> case altArmStratToLogicalHasType sig (ECoerR l' rt' : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyCoLamR k1 k2 kb lBody)
    AltStratPrim ka rest -> case alt of
        ELam _ _ a body -> case ht of
            TyLam kmp _ db fr -> case altArmStratTyEq db rest of
                Refl -> case altArmStratToLogicalHasType sig (ETerm a : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyLam kmp ka lBody fr)
    AltStratField ka rest -> case alt of
        ELam _ _ a body -> case ht of
            TyLam kmp _ db fr -> case altArmStratTyEq db rest of
                Refl -> case altArmStratToLogicalHasType sig (ETerm a : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyLam kmp ka lBody fr)
    AltStratFieldR ka kb rest -> case alt of
        ELamR _ _ _ a body -> case ht of
            TyLamR kmp _ _ db -> case altArmStratTyEq db rest of
                Refl -> case altArmStratToLogicalHasType sig (ERet a : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyLamR kmp ka kb lBody)

-- | Translate 'AltsOk' + 'AltsStratOk' into 'LogicalAltsOk'.
altsStratToLogicalAlts ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsOk sig g q alts cs ts r ->
    AltsStratOk sig g alts cs ->
    Maybe (LogicalAltsOk sig g q alts cs ts r)
altsStratToLogicalAlts sig g alts altsH altsS = case altsS of
    ASNil -> case altsH of
        AltsNil -> Just LAltsNil
    ASCons sAlt restS -> case alts of
        alt : alts' -> case altsH of
            AltsCons sm dAlt restH -> case altArmStratTyEq dAlt sAlt of
                Refl -> case altArmStratToLogicalHasType sig g alt dAlt sAlt of
                    Nothing -> Nothing
                    Just lAlt -> case altsStratToLogicalAlts sig g alts' restH restS of
                        Nothing -> Nothing
                        Just lRest -> Just (LAltsCons sm lAlt lRest)

-- | Translate a peeled retained case arm ('HasType' + 'AltRArmStratOk') into 'LogicalHasType'.
altRArmStratToLogicalHasType ::
    foreach (sig :: Sig) (g :: List Entry) (alt :: Expr) ->
    HasType sig g alt a ->
    AltRArmStratOk sig g fs alt a ->
    Maybe (LogicalHasType sig g L0 alt a)
altRArmStratToLogicalHasType sig g alt ht s = case s of
    AltRStratCo k1 k2 kb sb -> case alt of
        ECoLam l rt body -> case ht of
            TyCoLam _ _ _ db -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (ECoer l rt : g) body db sb of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyCoLam k1 k2 kb lBody)
    AltRStratField ka kb rest -> case alt of
        ELamR _ _ _ a body -> case ht of
            TyLamR kmp _ _ db -> case altRArmStratTyEq db rest of
                Refl -> case altRArmStratToLogicalHasType sig (ERet a : g) body db rest of
                    Nothing -> Nothing
                    Just lBody -> Just (LTyLamR kmp ka kb lBody)

-- | Translate 'AltsROk' + 'AltsRStratOk' into 'LogicalAltsROk'.
altsRStratToLogicalAltsR ::
    foreach (sig :: Sig) (g :: List Entry) (alts :: List Expr) ->
    AltsROk sig g q alts cs ts i d j r ->
    AltsRStratOk sig g alts cs ->
    Maybe (LogicalAltsROk sig g q alts cs ts i d j r)
altsRStratToLogicalAltsR sig g alts altsH altsS = case altsS of
    ASRNil -> case altsH of
        AltsRNil -> Just LAltsRNil
    ASRCons foS sAlt restS -> case alts of
        alt : alts' -> case altsH of
            AltsRCons foH fm dAlt restH -> case fieldsOfUnique foH foS of
                Eq2 Refl Refl -> case altRArmStratTyEq dAlt sAlt of
                    Refl -> case altRArmStratToLogicalHasType sig g alt dAlt sAlt of
                        Nothing -> Nothing
                        Just lAlt -> case altsRStratToLogicalAltsR sig g alts' restH restS of
                            Nothing -> Nothing
                            Just lRest -> Just (LAltsRCons foH fm lAlt lRest)

-- | Translate 'LitBranches' + 'LitBranchesStratOk' into 'LogicalLitBranches'.
litBranchesStratToLogical ::
    foreach (sig :: Sig) (g :: List Entry) (arms :: List Expr) ->
    LitBranches sig g ks arms r ->
    LitBranchesStratOk sig g lvl arms r ->
    Maybe (LogicalLitBranches sig g lvl ks arms r)
litBranchesStratToLogical sig g arms lbsH lbsS = case lbsS of
    LSBNil -> case lbsH of
        LBNil -> Just LLBNil
    LSBCons sArm restS -> case arms of
        arm : arms' -> case lbsH of
            LBCons dArm restH -> case stratToLogicalHasType sig g arm dArm sArm of
                Nothing -> Nothing
                Just lArm -> case litBranchesStratToLogical sig g arms' restH restS of
                    Nothing -> Nothing
                    Just lRest -> Just (LLBCons lArm lRest)

-- | Translate 'HasType' + 'StratSideOk' into 'LogicalHasType' (returns 'Nothing' only on 'EIntAdd').
stratToLogicalHasType ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    HasType sig g e a ->
    StratSideOk sig g lvl e a ->
    Maybe (LogicalHasType sig g lvl e a)
stratToLogicalHasType sig g e ht s = case s of
    SSVar l lrt -> Just (LTyVar l lrt)
    SSVarR l ka -> Just (LTyVarR l ka)
    SSVarTR l ka -> Just (LTyVarTR l ka)
    SSMatch -> Just LTyMatch
    SSMultOne -> Just LTyMultOne
    SSMultMany -> Just LTyMultMany
    SSMultMul sp sq -> case e of
        EMultMul p q -> case ht of
            TyMultMul dp dq -> case stratToLogicalHasType sig g p dp sp of
                Nothing -> Nothing
                Just lp -> case stratToLogicalHasType sig g q dq sq of
                    Nothing -> Nothing
                    Just lq -> Just (LTyMultMul lp lq)
    SSIntAdd _ _ -> Nothing
    SSLit -> Just LTyLit
    SSLam ka sb -> case e of
        ELam _ _ a body -> case ht of
            TyLam kmp _ db fr -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (ETerm a : g) body db sb of
                    Nothing -> Nothing
                    Just lb -> Just (LTyLam kmp ka lb fr)
    SSLamProg _ _ _ -> Nothing
    SSLamR ka kb sb -> case e of
        ELamR _ _ _ a body -> case ht of
            TyLamR kmp _ _ db -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (ERet a : g) body db sb of
                    Nothing -> Nothing
                    Just lb -> Just (LTyLamR kmp ka kb lb)
    SSLamRProg _ _ _ -> Nothing
    SSApp sf sa -> case e of
        EApp f arg -> case ht of
            TyApp df da -> case stratSideTyEq df sf of
                Refl -> case stratToLogicalHasType sig g f df sf of
                    Nothing -> Nothing
                    Just lf -> case stratToLogicalHasType sig g arg da sa of
                        Nothing -> Nothing
                        Just la -> Just (LTyApp lf la)
            TyAppR df _ -> case stratSideTyEq df sf of {}
    SSAppR sf sa -> case e of
        EApp f arg -> case ht of
            TyApp df _ -> case stratSideTyEq df sf of {}
            TyAppR df da -> case stratSideTyEq df sf of
                Refl -> case stratToLogicalHasType sig g f df sf of
                    Nothing -> Nothing
                    Just lf -> case stratToLogicalHasType sig g arg da sa of
                        Nothing -> Nothing
                        Just la -> Just (LTyAppR lf la)
    SSTLamIdx lwik kb sb -> case e of
        ETLam _ k body -> case ht of
            TyTLam _ _ db -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (EType k : g) body db sb of
                    Nothing -> Nothing
                    Just lb -> Just (LTyTLamIdx lwik kb lb)
    SSTAppIdx sf -> case e of
        ETApp f _ -> case ht of
            TyTApp df kt -> case stratSideTyEq df sf of
                Refl -> case stratToLogicalHasType sig g f df sf of
                    Nothing -> Nothing
                    Just lf -> Just (LTyTAppIdx lf kt)
    SSTLamType kb sb -> case e of
        ETLam _ KType body -> case ht of
            TyTLam _ _ db -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (EType KType : g) body db sb of
                    Nothing -> Nothing
                    Just lb -> Just (LTyTLamType kb lb)
    SSTAppType sf lkt -> case e of
        ETApp f _ -> case ht of
            TyTApp df _ -> case stratSideTyEq df sf of
                Refl -> case stratToLogicalHasType sig g f df sf of
                    Nothing -> Nothing
                    Just lf -> Just (LTyTAppType lf lkt)
    SSCoLam k1 k2 kb sb -> case e of
        ECoLam t1 t2 body -> case ht of
            TyCoLam _ _ _ db -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (ECoer t1 t2 : g) body db sb of
                    Nothing -> Nothing
                    Just lb -> Just (LTyCoLam k1 k2 kb lb)
    SSCoLamR kb sb -> case e of
        ECoLamR t1 t2 body -> case ht of
            TyCoLamR k1 k2 _ db -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig (ECoerR t1 t2 : g) body db sb of
                    Nothing -> Nothing
                    Just lb -> Just (LTyCoLamR k1 k2 kb lb)
    SSCoApp sf -> case e of
        ECoApp f _ -> case ht of
            TyCoApp df hco -> case stratSideTyEq df sf of
                Refl -> case stratToLogicalHasType sig g f df sf of
                    Nothing -> Nothing
                    Just lf -> Just (LTyCoApp lf hco)
    SSCoAppR sf -> case e of
        ECoAppR f _ -> case ht of
            TyCoAppR df hrco -> case stratSideTyEq df sf of
                Refl -> case stratToLogicalHasType sig g f df sf of
                    Nothing -> Nothing
                    Just lf -> Just (LTyCoAppR lf hrco)
    SSCastPrim hcoS se -> case e of
        ECast e0 _ -> case ht of
            TyCast de hcoH _ -> case coUnique hcoH hcoS of
                CoEndsEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> Just (LTyCastPrim le hcoS)
            TyCastPrim de hcoH -> case coUnique hcoH hcoS of
                CoEndsEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> Just (LTyCastPrim le hcoS)
    SSCast hcoS kt2 se -> case e of
        ECast e0 _ -> case ht of
            TyCast de hcoH _ -> case coUnique hcoH hcoS of
                CoEndsEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> Just (LTyCast le hcoS kt2)
            TyCastPrim _ hcoH -> case coUnique hcoH hcoS of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
            TyCastSolo _ hcoH _ -> case coUnique hcoH hcoS of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
    SSCastRPrim hrcoS se -> case e of
        ECastR e0 _ -> case ht of
            TyCastR de hrcoH _ -> case rcoUnique hrcoH hrcoS of
                CoEndsEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> Just (LTyCastRPrim le hrcoS)
            TyCastRPrim de hrcoH -> case rcoUnique hrcoH hrcoS of
                CoEndsEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> Just (LTyCastRPrim le hrcoS)
    SSCastR hrcoS kt2 se -> case e of
        ECastR e0 _ -> case ht of
            TyCastR de hrcoH _ -> case rcoUnique hrcoH hrcoS of
                CoEndsEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> Just (LTyCastR le hrcoS kt2)
            TyCastRPrim _ hrcoH -> case rcoUnique hrcoH hrcoS of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
            TyCastRSolo _ hrcoH _ -> case rcoUnique hrcoH hrcoS of
                CoEndsEq Refl Refl -> case kt2 of
                    LKConApp (Is d) (Is ts) _ _ -> tConAppAbsurd d ts Refl
    SSCon ldS lconS lkaS slotsS -> case e of
        ECon _ _ _ _ _ _ es -> case ht of
            TyCon (LookupAlg ldH algH) lconH _ slotsH -> case lookupUnique ldH ldS of
                Refl -> case algH of
                    AlgInd -> case lookupUnique lconH lconS of
                        Refl -> case slotsStratToLogicalSlots sig g es slotsH slotsS of
                            Nothing -> Nothing
                            Just lSlots -> Just (LTyCon ldS lconS lkaS lSlots)
    SSCaseMatch se lrt sm su -> case e of
        ECaseMatch e0 _ dm du -> case ht of
            TyCaseMatch de _ ddm ddu -> case stratToLogicalHasType sig g e0 de se of
                Nothing -> Nothing
                Just le -> case stratToLogicalHasType sig g dm ddm sm of
                    Nothing -> Nothing
                    Just lm -> case stratToLogicalHasType sig g du ddu su of
                        Nothing -> Nothing
                        Just lu -> Just (LTyCaseMatch le lrt lm lu)
    SSCaseLit se lrt slbs sdef -> case e of
        ECaseLit e0 _ _ arms def -> case ht of
            TyCaseLit de _ vks lbs ddef -> case stratSideTyEq de se of
                Refl -> case typeOfD sig g e0 de of
                    Is (TPrim p) -> case stratToLogicalHasType sig g e0 de se of
                        Nothing -> Nothing
                        Just le -> case litBranchesStratToLogical sig (ETerm (TPrim p) : g) arms lbs slbs of
                            Nothing -> Nothing
                            Just llbs -> case stratToLogicalHasType sig (ETerm (TPrim p) : g) def ddef sdef of
                                Nothing -> Nothing
                                Just ldef -> Just (LTyCaseLit le lrt vks llbs ldef)
    SSCase (Is tsS) se ldS lkaS lrt altsS -> case e of
        ECase _ e0 _ alts -> case ht of
            TyCase kq de ldH karH _ altsH -> case applyArgsSplit (typeOfD sig g e0 de) karH of
                Is2 (TCon dH) tsH -> case lookupIdx ldS of
                    Is dS -> case tConAppInj2 dH tsH dS tsS (stratSideTyEq de se) of
                        Eq2 Refl Refl -> case lookupAlgUnique (lookupAlgInd ldS) ldH of
                            AlgEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                                Nothing -> Nothing
                                Just le -> case altsStratToLogicalAlts sig g alts altsH altsS of
                                    Nothing -> Nothing
                                    Just lAlts -> Just (LTyCase kq le ldS lkaS lrt lAlts)
    SSCaseR (Is tsS) se ldS lkaS kr altsS -> case e of
        ECaseR _ _ e0 _ _ alts -> case ht of
            TyCaseR kq de ki hco ldH karH _ altsH -> case applyArgsSplit (typeOfD sig g e0 de) karH of
                Is2 (TCon dH) tsH -> case lookupIdx ldS of
                    Is dS -> case tConAppInj2 dH tsH dS tsS (stratSideTyEq de se) of
                        Eq2 Refl Refl -> case lookupAlgUnique (lookupAlgInd ldS) ldH of
                            AlgEq Refl Refl -> case stratToLogicalHasType sig g e0 de se of
                                Nothing -> Nothing
                                Just le -> case altsRStratToLogicalAltsR sig g alts altsH altsS of
                                    Nothing -> Nothing
                                    Just lAlts -> Just (LTyCaseR kq le ki hco ldS lkaS kr lAlts)
    SSLet ka se sb -> case e of
        ELet _ a e0 body -> case ht of
            TyLet kmp _ de db fr lio -> case stratSideTyEq db sb of
                Refl -> case stratToLogicalHasType sig g e0 de se of
                    Nothing -> Nothing
                    Just le -> case stratToLogicalHasType sig (ETerm a : g) body db sb of
                        Nothing -> Nothing
                        Just lb -> Just (LTyLet kmp ka le lb fr lio)
    SSAbsurd kr -> case ht of
        TyAbsurd hco ap _ -> Just (LTyAbsurd hco ap kr)
    SS0To1 s0 -> case stratToLogicalHasType sig g e ht s0 of
        Nothing -> Nothing
        Just l0 -> Just (LTy0To1 l0)

-- | Translate a 'LogicalModeOk' derivation into 'LogicalHasType' (returns 'Nothing' only on 'EIntAdd').
logicalModeOkToLogicalHasType ::
    foreach (sig :: Sig) (g :: List Entry) (e :: Expr) ->
    LogicalModeOk sig g ms lvl e a ->
    Maybe (LogicalHasType sig g lvl e a)
logicalModeOkToLogicalHasType sig g e (MkLogicalModeOk ht _ st) =
    stratToLogicalHasType sig g e ht st

-- | Translate a closed 'ModeL', 'EFix'-free 'LogicalHasType' derivation into 'LogicalModeOk'.
logicalHasTypeToLogicalModeOkClosed ::
    foreach (sig :: Sig) (lvl :: Level) (e :: Expr) (a :: Ty) ->
    LogicalHasType sig [] lvl e a ->
    Maybe (LogicalModeOk sig [] [] lvl e a)
logicalHasTypeToLogicalModeOkClosed sig lvl e a dl =
    checkLogicalModeOkClosed sig lvl e a (logicalToHasType sig dl)

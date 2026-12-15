{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Consistency-free semantic relation @S^L_T@, typed entries @Ent@,
shared-base world pushout, and Lemmas 1 through 8 (including Cast-Inv and
closing-pair diagonals) for fragment F of function extensionality.

See Note [Semantic relation on erased terms and world pushout].
-}
module DHCore.Dep.FunExt.SemRel (
    -- * Nominal equality datatype declaration (:=:)
    EqOrientation (..),
    eqSlotFor (..),
    NominalEqDecl (..),
    UBulletU,
    ErasedRefl,
    erasedRefl (..),
    erasedReflClosed,
    groundNotNominalEq,
    nominalEqUnique,

    -- * Semantic world weakenings and shared-base world pushout
    InsertWorld (..),
    insertWorldToInsert,
    insertWorldTarget,
    InsertWorldDiamond (..),
    insertWorldDiamond,
    WorldWk (..),
    worldWkThin,
    worldWkTargetCtx,
    worldWkToCoerWk,
    worldWkTarget,
    worldWkTop,
    worldWkComp,
    worldWkLift,
    WorldPushout (..),
    worldWkPushout,

    -- * Typed entries (fix (b))
    EntWitness (..),
    Ent (..),
    entWitnessWk,
    entWitnessStrengthenTop,
    entWitnessCastTyEq,
    entWk,
    entStrengthenTop,
    entSym,
    entCastTyEq,
    groundValueInWorld,
    groundEnt,

    -- * Stratified semantic relation S^L_T
    ReachesLam (..),
    SemRelGround (..),
    SemRelEq (..),
    SemRelArr (..),
    SemRelPi (..),
    SemRelCoArr (..),
    SemRelEmpty (..),
    SemRelAt,
    SemRel (..),
    semRelEmptyVoid,

    -- * Lemma 1: Canonical trees and Nat field relation
    NatFieldRel (..),
    natFieldRelToSemRel,
    semRelToNatFieldRel,
    groundValueEqFromJoin,

    -- * Lemma 2: Expansion under ParNomStar
    semRelExpandLeftAt,
    semRelExpandRightAt,
    semRelExpandLeft,
    semRelExpandRight,

    -- * Lemma 7: World weakening and strengthening
    semRelWkAt,
    semRelWk,
    semRelStrengthenOneAt,
    semRelStrengthenWkAt,
    semRelStrengthenTopAt,
    semRelStrengthenTop,

    -- * Lemma 3: Partial equivalence relation (PER)
    semRelSymAt,
    semRelSym,
    semRelTransAt,
    semRelTrans,

    -- * Lemmas 4 and 4': Index invariance (Cast-Inv) and coercion instance
    kApp3EqInv,
    idxKindFTyEqRefl,
    leafToIdxEqModTyEq,
    semRelIndexInvAt,
    semRelIndexInv,
    semRelCoInst,

    -- * Lemma 6: Bridges at closed fragment-F index kinds
    semRelToIdxEqData,
    semRelToIdxEqFun,
    idxEqToSemRelData,

    -- * Lemma 8: Closing pairs, weakening, diagonals, and lookup
    EntryRel (..),
    ClosingPair (..),
    closingPairWorld,
    closingPairLeft,
    closingPairRight,
    closingPairWk,
    closingPairDiagLeft,
    closingPairDiagRight,
    closingPairSym,
    ClosingHit (..),
    closingPairLookup,
) where

import DHCore.Arith (LE (..), Neq (..), invNeqSucc, leRefl, leShiftVar, leSuccR, leTrans, ltLeTrans, shiftVarLtE)
import DHCore.Dep.AppendixC.Determinacy (kindUnique)
import DHCore.Dep.AppendixC.Scoping (ScopedU (..), ScopedUs (..))
import DHCore.Dep.Context (Insert (..), Is (..))
import DHCore.Dep.Erase (eraseE (..), eraseShiftTy, eraseTy (..))
import DHCore.Dep.EraseCoerFree (NoVarU (..), NoVarUs (..))
import DHCore.Dep.FunExt.ClosedErase (
    CloseItem (..),
    ClosedU,
    CoerCtx (..),
    closeItemRepl (..),
    coerCtxClosedKind,
    coerCtxClosedTy,
    parNomStarAppLeft,
 )
import DHCore.Dep.FunExt.GroundArrow (
    GroundDatatype (..),
    GroundDecl (..),
    GroundSettlement (..),
    GroundValue (..),
    groundValueHasType,
 )
import DHCore.Dep.FunExt.IdxEq (
    IdxEq (..),
    IdxKindF (..),
    groundDeclUnique,
    idxEqOfJoin,
    idxEqSym,
    idxEqTrans,
 )
import DHCore.Dep.FunExt.Nat (natValue (..), natValueTree)
import DHCore.Dep.FunExt.Observation (observeJoin, observeTrans)
import DHCore.Dep.FunExt.Tree (ConstructorTree (..), SameTree (..), reachesObservedTree, sameTreeObservations)
import DHCore.Dep.FunExt.TyEq (
    FKinded,
    FunExtWorld (..),
    LeafRel (..),
    TyEq (..),
    TyEqApp (..),
    TyEqArr (..),
    TyEqAt,
    TyEqCoArr (..),
    TyEqExact (..),
    TyEqLeaf (..),
    TyEqPiL (..),
    TyEqPiP (..),
    TyShape (..),
    fKindedToHasKind,
    leafStrengthen,
    tyEqCoInstSame,
    tyEqRefl,
    tyEqSym,
    tyEqSymAt,
    tyEqTrans,
    tyEqTransAt,
    tyEqWk,
    tyEqWkAt,
    tyShape (..),
    tyShapeInstCo,
    tyShapeInstTmGround,
    tyShapeShift,
    tyShapeShiftThin,
    worldCoerCtx,
    worldLookupEq,
 )
import DHCore.Dep.FunExt.World (
    CloseHit (..),
    CloseSub (..),
    CoerWk (..),
    CoerWkFromEmpty (..),
    StrengthenedKindThin (..),
    Thin,
    actEThin (..),
    actEntryThin (..),
    actEntryThinCoer,
    actEntryThinRet,
    actEntryThinWk,
    actKindThin (..),
    actTyThin (..),
    appendCtx (..),
    appendThin (..),
    coerWkCo,
    coerWkFromEmpty,
    coerWkKind,
    coerWkLift,
    coerWkStrengthenKind,
    coerWkTop,
    coerWkTy,
    coerWkWfEntry,
    eraseShiftEThinClosed,
    eraseShiftTyThinClosed,
    isSizeTy (..),
    isSizeTyShiftThin,
    liftThin (..),
    liftThinN (..),
    liftThinNAppend,
    liftThinNSucc,
    liftThinNZero,
    shiftCloseItemThin (..),
    shiftCloseSubThin (..),
    shiftCoThin (..),
    shiftEThin (..),
    shiftEntryCoerThin,
    shiftEntryRetThin,
    shiftEntryThin (..),
    shiftKindThin (..),
    shiftRArgThin (..),
    shiftTyThin (..),
    shiftTyThinAppend,
    shiftTyThinInstCo,
    shiftTyThinInstTm,
 )
import DHCore.Dep.Lemmas (shiftShiftE, shiftShiftRepl, shiftShiftTy, shiftSubstE, shiftSubstTy, substShiftE, substShiftTy)
import DHCore.Dep.LocalContext (WfEntry (..))
import DHCore.Dep.Meta (kindedCanon)
import DHCore.Dep.Par (
    ConJoinNom (..),
    JoinNom,
    ParNom (..),
    ParNomStar,
    ParsNom (..),
    conJoinNom,
    confluenceNom,
 )
import DHCore.Dep.Prim.RuntimeRep (LevityVal (..), SortTyCon (..))
import DHCore.Dep.Rel (toIrrel)
import DHCore.Dep.Sig (Con (..), Decl (..), Eqn (..), Lookup (..), Sig, Slot (..), lookupUnique)
import DHCore.Dep.Subst (HitM (..), SubstAtM (..), kindSubst)
import DHCore.Dep.Syntax (
    Co (..),
    Expr (..),
    KTyClass (..),
    KType,
    KVal,
    Kind (..),
    MatchFlag (..),
    RArg (..),
    Repl (..),
    RetVis (..),
    TermMode (..),
    Ty (..),
    TypeHeadLifted,
    addNat (..),
    coerRepl (..),
    instCo (..),
    instTm (..),
    shiftCo (..),
    shiftE (..),
    shiftKind (..),
    shiftRepl (..),
    shiftReplN (..),
    shiftTy (..),
    tConApp (..),
    typeRepl (..),
    unitBody (..),
 )
import DHCore.Dep.Typing (
    CoHas (..),
    Entry (..),
    EvalMode (..),
    HasKind (..),
    HasType,
    LookupEntry (..),
    shiftEntry (..),
 )
import DHCore.Dep.Untyped (U (..), shiftU (..), shiftUs (..), uBullet (..))
import DHCore.Type (shiftVar (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All (..), All2 (..))
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..), starTrans)
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Semantic relation on erased terms and world pushout]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'SemRelAt' defines the one-sided semantic relation @S^L_T(u1, u2)@ on closed
erased terms by structural recursion on 'TyShape', strictly stratified above
"DHCore.Dep.FunExt.TyEq".

  1. Semantic world weakenings ('WorldWk') iterate valid coercion insertions
     ('InsertWorld'). Two extensions of a shared base world admit a
     constructive pushout ('worldWkPushout') whose two composite thinning
     paths act identically at every lift depth @n@ on types from the base
     world.
  2. Typed entries ('Ent') implement fix (b): each side supplies a typed
     witness in a 'WorldWk' extension of the current world at a type
     semantically equal to the weakened index. World weakening of 'Ent' uses
     'worldWkPushout'; strengthening across any 'WorldWk' composes that
     weakening on the left.
  3. Weakening and single-step strengthening of 'SemRelAt' are bundled in one
     structural recursion ('wkStrAt') on 'TyShape' so that contravariant
     arrow domains descend strictly in 'TyShape' without mutual recursion.
  4. At nominal propositional equality @(:~:)@, 'SemRelEq' requires both
     erased terms to reach 'erasedRefl' = @UCon (Succ d) Zero [uBullet]@ and
     requires 'IdxEq' at a closed fragment-F index kind.
  5. All lemmas (Lemmas 1 through 8, including Cast-Inv and closing-pair
     diagonals) use only 'ParNom', 'TyEq', and syntactic weakening and
     substitution, with zero imports of any consistency module.
-}

--------------------------------------------------------------------------------
-- Part 1: Nominal equality datatype declaration (:=:)
--------------------------------------------------------------------------------

-- | Orientation of the single nominal equation slot carried by @Refl@.
data EqOrientation = EqOrientBA | EqOrientAB

-- | Constructor slot for @Refl@ under the given equation orientation.
eqSlotFor :: EqOrientation -> Slot
eqSlotFor EqOrientBA =
    SEq
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ (Succ Zero))))
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ (Succ Zero))))
        (MkEqn (TVar Zero) (TVar (Succ Zero)))
eqSlotFor EqOrientAB =
    SEq
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ (Succ Zero))))
        (KTy (KClassVal (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) (TVar (Succ (Succ Zero))))
        (MkEqn (TVar (Succ Zero)) (TVar Zero))

-- | Declaration witness that datatype @d@ is nominal propositional equality @(:~:)@.
type NominalEqDecl :: Sig -> Nat -> Type
data NominalEqDecl sig d where
    MkNominalEqDecl ::
        foreach (orient :: EqOrientation) ->
        Lookup sig d (MkDecl [KType, KVal (TVar Zero), KVal (TVar (Succ Zero))] [MkCon [eqSlotFor orient]]) ->
        NominalEqDecl sig d

-- | Expanded constructor form of 'uBullet' matching @conArgsUOrd (TagCo : _)@ definitionally.
type UBulletU =
    UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []

-- | Type-level alias for the exact closed erasure of every @Refl@ value for equality datatype @d@.
type ErasedRefl d = UCon (Succ d) Zero [UBulletU]

-- | Exact closed erasure of every @Refl@ value for equality datatype @d@.
erasedRefl :: Nat -> U
erasedRefl d = UCon (Succ d) Zero [uBullet]

-- | 'ErasedRefl' is a closed erased term.
erasedReflClosed :: foreach (d :: Nat) -> ClosedU (ErasedRefl d)
erasedReflClosed _ = SUCon (SUsCons (SUNode SUsNil) SUsNil)

-- | A ground datatype (0 parameters) cannot also be a nominal equality datatype (3 parameters).
groundNotNominalEq :: GroundDecl sig dom d -> NominalEqDecl sig d -> Void
groundNotNominalEq (GroundNatDecl l1) (MkNominalEqDecl _ l2) = case lookupUnique l1 l2 of {}
groundNotNominalEq (GroundBoolDecl l1) (MkNominalEqDecl _ l2) = case lookupUnique l1 l2 of {}
groundNotNominalEq (GroundEmptyDecl l1) (MkNominalEqDecl _ l2) = case lookupUnique l1 l2 of {}

-- | Injectivity of 'eqSlotFor'.
eqSlotForInj :: foreach (o1 :: EqOrientation) (o2 :: EqOrientation) -> eqSlotFor o1 :~: eqSlotFor o2 -> o1 :~: o2
eqSlotForInj EqOrientBA EqOrientBA _ = Refl
eqSlotForInj EqOrientAB EqOrientAB _ = Refl
eqSlotForInj EqOrientBA EqOrientAB eq = case eq of {}
eqSlotForInj EqOrientAB EqOrientBA eq = case eq of {}

-- | Two 'NominalEqDecl' witnesses at the same datatype index agree on orientation.
nominalEqUnique ::
    foreach (o1 :: EqOrientation) (o2 :: EqOrientation) ->
    Lookup sig d (MkDecl [KType, KVal (TVar Zero), KVal (TVar (Succ Zero))] [MkCon [eqSlotFor o1]]) ->
    Lookup sig d (MkDecl [KType, KVal (TVar Zero), KVal (TVar (Succ Zero))] [MkCon [eqSlotFor o2]]) ->
    o1 :~: o2
nominalEqUnique o1 o2 l1 l2 = case lookupUnique l1 l2 of
    Refl -> eqSlotForInj o1 o2 Refl

--------------------------------------------------------------------------------
-- Part 2: Semantic world weakenings and shared-base world pushout
--------------------------------------------------------------------------------

-- | Symmetry of propositional equality.
symEq :: a :~: b -> b :~: a
symEq Refl = Refl

-- | Helper: @addNat n Zero :~: n@.
addNatZeroR :: foreach (n :: Nat) -> addNat n Zero :~: n
addNatZeroR Zero = Refl
addNatZeroR (Succ n) = case addNatZeroR n of Refl -> Refl

-- | Helper: @addNat n (Succ c) :~: Succ (addNat n c)@.
addNatSuccR :: foreach (n :: Nat) (c :: Nat) -> addNat n (Succ c) :~: Succ (addNat n c)
addNatSuccR Zero _ = Refl
addNatSuccR (Succ n) c = case addNatSuccR n c of Refl -> Refl

-- | Helper: @n <= addNat n c@.
leAddNatR :: foreach (n :: Nat) (c :: Nat) -> LE n (addNat n c)
leAddNatR Zero _ = LEZero
leAddNatR (Succ n) c = LESucc (leAddNatR n c)

-- | Single-step valid coercion insertion into a semantic world.
type InsertWorld :: Sig -> Nat -> Ty -> Ty -> List Entry -> List Entry -> Type
data InsertWorld sig c a b w wm where
    IWZ ::
        WfEntry sig w (ECoer a b) ->
        TyEq sig w a b ->
        InsertWorld sig Zero a b w (ECoer a b : w)
    IWS ::
        forall sig a b c w wm.
        foreach (x :: Ty) (y :: Ty) ->
        InsertWorld sig c a b w wm ->
        InsertWorld sig (Succ c) a b (ECoer x y : w) (ECoer (shiftTy c x) (shiftTy c y) : wm)

-- | Forget the semantic validity carried by 'InsertWorld' to obtain a plain 'Insert'.
insertWorldToInsert :: InsertWorld sig c a b w wm -> Insert c (ECoer a b) w wm
insertWorldToInsert (IWZ _ _) = InsZ
insertWorldToInsert (IWS _ _ iw) = InsS (insertWorldToInsert iw)

-- | A valid coercion insertion maps a semantic world to a semantic world.
insertWorldTarget ::
    foreach (sig :: Sig) (c :: Nat) (a :: Ty) (b :: Ty) (w :: List Entry) (wm :: List Entry) ->
    FunExtWorld sig w ->
    InsertWorld sig c a b w wm ->
    FunExtWorld sig wm
insertWorldTarget _ Zero _ _ _ _ fw (IWZ we eq) = WCons fw we eq
insertWorldTarget sig (Succ c) a b (ECoer x y : w0) (ECoer _ _ : wm0) (WCons fw0 we0 eq0) (IWS _ _ iw) =
    let fwm0 = insertWorldTarget sig c a b w0 wm0 fw0 iw
        wk0 = CWStep c a b wm0 (insertWorldToInsert iw) CWId
        we0' = coerWkWfEntry sig w0 (ECoer x y) wk0 we0
        eq0' = tyEqWk sig w0 wm0 [c] x y (worldCoerCtx fw0) wk0 eq0
     in WCons fwm0 we0' eq0'

-- | Single-step pushout diamond for two 'InsertWorld' steps out of a shared semantic world.
type InsertWorldDiamond :: Sig -> Nat -> Nat -> List Entry -> List Entry -> List Entry -> Type
data InsertWorldDiamond sig c1 c2 w w1 w2 where
    MkInsertWorldDiamond ::
        forall sig c1 c2 w w1 w2.
        foreach (c12 :: Nat) (c21 :: Nat) (w12 :: List Entry) (a12 :: Ty) (b12 :: Ty) (a21 :: Ty) (b21 :: Ty) ->
        InsertWorld sig c12 a12 b12 w1 w12 ->
        InsertWorld sig c21 a21 b21 w2 w12 ->
        (foreach (n :: Nat) (t :: Ty) -> shiftTy (addNat n c12) (shiftTy (addNat n c1) t) :~: shiftTy (addNat n c21) (shiftTy (addNat n c2) t)) ->
        InsertWorldDiamond sig c1 c2 w w1 w2

-- | Build the pushout diamond for two single-step valid coercion insertions.
insertWorldDiamond ::
    foreach (sig :: Sig) (c1 :: Nat) (c2 :: Nat) (a1 :: Ty) (b1 :: Ty) (a2 :: Ty) (b2 :: Ty) (w :: List Entry) (w1 :: List Entry) (w2 :: List Entry) ->
    FunExtWorld sig w ->
    InsertWorld sig c1 a1 b1 w w1 ->
    InsertWorld sig c2 a2 b2 w w2 ->
    InsertWorldDiamond sig c1 c2 w w1 w2
insertWorldDiamond sig Zero Zero a1 b1 a2 b2 w _ _ fw (IWZ we1 eq1) (IWZ we2 eq2) =
    let wk2 = coerWkTop a2 b2 w
        we1' = coerWkWfEntry sig w (ECoer a1 b1) wk2 we1
        eq1' = tyEqWk sig w (ECoer a2 b2 : w) [Zero] a1 b1 (worldCoerCtx fw) wk2 eq1
     in MkInsertWorldDiamond
            (Succ Zero)
            Zero
            (ECoer (shiftTy Zero a1) (shiftTy Zero b1) : ECoer a2 b2 : w)
            a2
            b2
            (shiftTy Zero a1)
            (shiftTy Zero b1)
            (IWS a1 b1 (IWZ we2 eq2))
            (IWZ we1' eq1')
            ( \n t ->
                case addNatZeroR n of
                    Refl -> case addNatSuccR n Zero of
                        Refl -> case addNatZeroR n of
                            Refl -> shiftShiftTy @n @n (leRefl n) t
            )
insertWorldDiamond sig Zero (Succ c2) a1 b1 a2 b2 (ECoer x y : w0) _ (ECoer _ _ : w20) fw (IWZ we1 eq1) (IWS _ _ iw2) =
    let w2 = ECoer (shiftTy c2 x) (shiftTy c2 y) : w20
        wk2 = CWStep (Succ c2) a2 b2 w2 (InsS (insertWorldToInsert iw2)) CWId
        we1' = coerWkWfEntry sig (ECoer x y : w0) (ECoer a1 b1) wk2 we1
        eq1' = tyEqWk sig (ECoer x y : w0) w2 [Succ c2] a1 b1 (worldCoerCtx fw) wk2 eq1
     in MkInsertWorldDiamond
            (Succ (Succ c2))
            Zero
            (ECoer (shiftTy (Succ c2) a1) (shiftTy (Succ c2) b1) : w2)
            a2
            b2
            (shiftTy (Succ c2) a1)
            (shiftTy (Succ c2) b1)
            (IWS a1 b1 (IWS x y iw2))
            (IWZ we1' eq1')
            ( \n t ->
                case addNatZeroR n of
                    Refl -> case addNatSuccR n (Succ c2) of
                        Refl -> shiftShiftTy @n @(addNat n (Succ c2)) (leAddNatR n (Succ c2)) t
            )
insertWorldDiamond sig (Succ c1) Zero a1 b1 a2 b2 (ECoer x y : w0) (ECoer _ _ : w10) _ fw (IWS _ _ iw1) (IWZ we2 eq2) =
    let w1 = ECoer (shiftTy c1 x) (shiftTy c1 y) : w10
        wk1 = CWStep (Succ c1) a1 b1 w1 (InsS (insertWorldToInsert iw1)) CWId
        we2' = coerWkWfEntry sig (ECoer x y : w0) (ECoer a2 b2) wk1 we2
        eq2' = tyEqWk sig (ECoer x y : w0) w1 [Succ c1] a2 b2 (worldCoerCtx fw) wk1 eq2
     in MkInsertWorldDiamond
            Zero
            (Succ (Succ c1))
            (ECoer (shiftTy (Succ c1) a2) (shiftTy (Succ c1) b2) : w1)
            (shiftTy (Succ c1) a2)
            (shiftTy (Succ c1) b2)
            a1
            b1
            (IWZ we2' eq2')
            (IWS a2 b2 (IWS x y iw1))
            ( \n t ->
                case addNatZeroR n of
                    Refl -> case addNatSuccR n (Succ c1) of
                        Refl -> symEq (shiftShiftTy @n @(addNat n (Succ c1)) (leAddNatR n (Succ c1)) t)
            )
insertWorldDiamond sig (Succ c1) (Succ c2) a1 b1 a2 b2 (ECoer x y : w0) (ECoer _ _ : w10) (ECoer _ _ : w20) (WCons fw0 _ _) (IWS _ _ iw1) (IWS _ _ iw2) =
    case insertWorldDiamond sig c1 c2 a1 b1 a2 b2 w0 w10 w20 fw0 iw1 iw2 of
        MkInsertWorldDiamond c12 c21 w120 a12 b12 a21 b21 iw12 iw21 shEq ->
            case shEq Zero x of
                Refl -> case shEq Zero y of
                    Refl ->
                        MkInsertWorldDiamond
                            (Succ c12)
                            (Succ c21)
                            (ECoer (shiftTy c12 (shiftTy c1 x)) (shiftTy c12 (shiftTy c1 y)) : w120)
                            a12
                            b12
                            a21
                            b21
                            (IWS (shiftTy c1 x) (shiftTy c1 y) iw12)
                            (IWS (shiftTy c2 x) (shiftTy c2 y) iw21)
                            ( \n t ->
                                case addNatSuccR n c12 of
                                    Refl -> case addNatSuccR n c1 of
                                        Refl -> case addNatSuccR n c21 of
                                            Refl -> case addNatSuccR n c2 of
                                                Refl -> shEq (Succ n) t
                            )

-- | Semantic world weakening: a sequence of valid coercion insertions.
type WorldWk :: Sig -> Thin -> List Entry -> List Entry -> Type
data WorldWk sig th w w' where
    WWId :: WorldWk sig [] w w
    WWStep ::
        forall sig w w' cs.
        foreach (c :: Nat) (a :: Ty) (b :: Ty) (wm :: List Entry) ->
        InsertWorld sig c a b w wm ->
        WorldWk sig cs wm w' ->
        WorldWk sig (c : cs) w w'

-- | Recover the thinning list from a 'WorldWk'.
worldWkThin :: WorldWk sig th w w' -> Is th
worldWkThin WWId = Is []
worldWkThin (WWStep c _ _ _ _ rest) = case worldWkThin rest of Is cs -> Is (c : cs)

-- | Recover the target context from a 'WorldWk'.
worldWkTargetCtx :: foreach (w :: List Entry) -> WorldWk sig th w w' -> Is w'
worldWkTargetCtx w WWId = Is w
worldWkTargetCtx _ (WWStep _ _ _ wm _ rest) = worldWkTargetCtx wm rest

-- | Forget semantic validity of a 'WorldWk' to obtain a plain 'CoerWk'.
worldWkToCoerWk :: WorldWk sig th w w' -> CoerWk th w w'
worldWkToCoerWk WWId = CWId
worldWkToCoerWk (WWStep c a b wm iw rest) = CWStep c a b wm (insertWorldToInsert iw) (worldWkToCoerWk rest)

-- | Every 'WorldWk' maps a semantic world to a semantic world.
worldWkTarget :: foreach (sig :: Sig) (w :: List Entry) -> FunExtWorld sig w -> WorldWk sig th w w' -> FunExtWorld sig w'
worldWkTarget _ _ fw WWId = fw
worldWkTarget sig w fw (WWStep c a b wm iw rest) =
    worldWkTarget sig wm (insertWorldTarget sig c a b w wm fw iw) rest

-- | Insert a single valid coercion entry at the top of a semantic world.
worldWkTop ::
    foreach (a :: Ty) (b :: Ty) (w :: List Entry) ->
    WfEntry sig w (ECoer a b) ->
    TyEq sig w a b ->
    WorldWk sig [Zero] w (ECoer a b : w)
worldWkTop a b w we eq = WWStep Zero a b (ECoer a b : w) (IWZ we eq) WWId

-- | Compose two semantic world weakenings.
worldWkComp :: WorldWk sig th1 w1 w2 -> WorldWk sig th2 w2 w3 -> WorldWk sig (appendThin th1 th2) w1 w3
worldWkComp WWId ww2 = ww2
worldWkComp (WWStep c a b wm iw rest) ww2 = WWStep c a b wm iw (worldWkComp rest ww2)

-- | Lift a semantic world weakening under a top coercion entry.
worldWkLift ::
    foreach (x :: Ty) (y :: Ty) ->
    WorldWk sig th w w' ->
    WorldWk sig (liftThin th) (ECoer x y : w) (ECoer (shiftTyThin th x) (shiftTyThin th y) : w')
worldWkLift _ _ WWId = WWId
worldWkLift x y (WWStep c a b wm iw rest) =
    WWStep (Succ c) a b (ECoer (shiftTy c x) (shiftTy c y) : wm) (IWS x y iw) (worldWkLift (shiftTy c x) (shiftTy c y) rest)

-- | Shared-base pushout of two semantic world weakenings.
type WorldPushout :: Sig -> Thin -> Thin -> List Entry -> List Entry -> List Entry -> Type
data WorldPushout sig th1 th2 w w1 w2 where
    MkWorldPushout ::
        forall sig th1 th2 w w1 w2.
        foreach (w3 :: List Entry) (th13 :: Thin) (th23 :: Thin) ->
        WorldWk sig th13 w1 w3 ->
        WorldWk sig th23 w2 w3 ->
        (foreach (n :: Nat) (t :: Ty) -> shiftTyThin (liftThinN n (appendThin th1 th13)) t :~: shiftTyThin (liftThinN n (appendThin th2 th23)) t) ->
        WorldPushout sig th1 th2 w w1 w2

-- | Right identity of 'appendThin'.
appendThinNilLocal :: foreach (th :: Thin) -> appendThin th [] :~: th
appendThinNilLocal [] = Refl
appendThinNilLocal (_ : cs) = case appendThinNilLocal cs of Refl -> Refl

-- | Associativity of 'appendThin'.
appendThinAssocLocal :: foreach (x :: Thin) (y :: Thin) (z :: Thin) -> appendThin (appendThin x y) z :~: appendThin x (appendThin y z)
appendThinAssocLocal [] _ _ = Refl
appendThinAssocLocal (_ : xs) y z = case appendThinAssocLocal xs y z of Refl -> Refl

-- | Push out one 'InsertWorld' step against a multi-step 'WorldWk'.
worldWkPushoutStep ::
    foreach (sig :: Sig) (c1 :: Nat) (a1 :: Ty) (b1 :: Ty) (th2 :: Thin) (w :: List Entry) (w1 :: List Entry) (w2 :: List Entry) ->
    FunExtWorld sig w ->
    InsertWorld sig c1 a1 b1 w w1 ->
    WorldWk sig th2 w w2 ->
    WorldPushout sig [c1] th2 w w1 w2
worldWkPushoutStep _ c1 a1 b1 [] w w1 _ _ iw1 WWId =
    MkWorldPushout w1 [] [c1] WWId (WWStep c1 a1 b1 w1 iw1 WWId) (\_ _ -> Refl)
worldWkPushoutStep sig c1 a1 b1 (c2 : cs2) w w1 w2 fw iw1 (WWStep _ a2 b2 wm2 iw2 rest2) =
    case insertWorldDiamond sig c1 c2 a1 b1 a2 b2 w w1 wm2 fw iw1 iw2 of
        MkInsertWorldDiamond c12 c21 wm12 a12 b12 a21 b21 iw12 iw21 shEq ->
            let fwm2 = insertWorldTarget sig c2 a2 b2 w wm2 fw iw2
             in case worldWkPushoutStep sig c21 a21 b21 cs2 wm2 wm12 w2 fwm2 iw21 rest2 of
                    MkWorldPushout w3 thM3 th23 wwM3 ww23 shRest ->
                        MkWorldPushout
                            w3
                            (c12 : thM3)
                            th23
                            (WWStep c12 a12 b12 wm12 iw12 wwM3)
                            ww23
                            (\n t -> case shEq n t of Refl -> shRest n (shiftTy (addNat n c2) t))

-- | Construct the shared-base pushout of any two semantic world weakenings out of a semantic world @w@.
worldWkPushout ::
    foreach (sig :: Sig) (th1 :: Thin) (th2 :: Thin) (w :: List Entry) (w1 :: List Entry) (w2 :: List Entry) ->
    FunExtWorld sig w ->
    WorldWk sig th1 w w1 ->
    WorldWk sig th2 w w2 ->
    WorldPushout sig th1 th2 w w1 w2
worldWkPushout _ [] th2 _ _ w2 _ WWId ww2 =
    MkWorldPushout w2 th2 [] ww2 WWId (\_ _ -> case appendThinNilLocal th2 of Refl -> Refl)
worldWkPushout sig (c1 : cs1) th2 w w1 w2 fw (WWStep _ a1 b1 wm1 iw1 rest1) ww2 =
    case worldWkPushoutStep sig c1 a1 b1 th2 w wm1 w2 fw iw1 ww2 of
        MkWorldPushout wm12 thM2 th2M wwM2 ww2M shTop ->
            let fwm1 = insertWorldTarget sig c1 a1 b1 w wm1 fw iw1
             in case worldWkPushout sig cs1 thM2 wm1 w1 wm12 fwm1 rest1 wwM2 of
                    MkWorldPushout w3 th13 thM3 ww13 wwM3 shBot ->
                        MkWorldPushout
                            w3
                            th13
                            (appendThin th2M thM3)
                            ww13
                            (worldWkComp ww2M wwM3)
                            ( \n t ->
                                case shBot n (shiftTy (addNat n c1) t) of
                                    Refl -> case liftThinNAppend n thM2 thM3 of
                                        Refl -> case shiftTyThinAppend (liftThinN n thM2) (liftThinN n thM3) (shiftTy (addNat n c1) t) of
                                            Refl -> case shTop n t of
                                                Refl -> case liftThinNAppend n (appendThin th2 th2M) thM3 of
                                                    Refl -> case shiftTyThinAppend (liftThinN n (appendThin th2 th2M)) (liftThinN n thM3) t of
                                                        Refl -> case appendThinAssocLocal th2 th2M thM3 of Refl -> Refl
                            )

--------------------------------------------------------------------------------
-- Part 3: Typed entries (fix (b))
--------------------------------------------------------------------------------

-- | One typed witness for an erased term in a semantic world extension (fix (b)).
type EntWitness :: Sig -> List Entry -> Ty -> U -> Type
data EntWitness sig w a u where
    MkEntWitness ::
        forall sig w a u.
        foreach (w1 :: List Entry) (th1 :: Thin) (e1 :: Expr) (a1 :: Ty) ->
        WorldWk sig th1 w w1 ->
        HasKind sig w1 a1 KType ->
        HasType sig w1 e1 a1 ->
        isSizeTy a1 :~: False ->
        TyEq sig w1 a1 (shiftTyThin th1 a) ->
        eraseE e1 :~: u ->
        EntWitness sig w a u

-- | Entry membership @Ent_W(A)@ for a pair of closed erased terms (fix (b)).
type Ent :: Sig -> (List Entry -> Ty -> U -> U -> Type) -> List Entry -> Ty -> U -> U -> Type
data Ent sig relA w a u1 u2 where
    MkEnt ::
        EntWitness sig w a u1 ->
        EntWitness sig w a u2 ->
        relA w a u1 u2 ->
        Ent sig relA w a u1 u2

-- | Weaken an 'EntWitness' across any semantic world weakening using 'worldWkPushout'.
entWitnessWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (a :: Ty) (u :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    EntWitness sig w a u ->
    EntWitness sig w' (shiftTyThin th a) u
entWitnessWk sig w w' th a _ fw ww (MkEntWitness w1 th1 e1 a1 ww1 hk1 de1 ns1 eq1 er1) =
    case worldWkPushout sig th1 th w w1 w' fw ww1 ww of
        MkWorldPushout w3 th13 th'3 ww13 ww'3 shEq ->
            let fw1 = worldWkTarget sig w fw ww1
                cc1 = worldCoerCtx fw1
                wk13 = worldWkToCoerWk ww13
                hk3 = coerWkKind sig w1 a1 wk13 hk1
                de3 = coerWkTy sig w1 e1 wk13 de1
                eq3 = tyEqWk sig w1 w3 th13 a1 (shiftTyThin th1 a) cc1 wk13 eq1
                cu1 = coerCtxClosedTy sig w1 e1 cc1 de1
             in case isSizeTyShiftThin th13 a1 of
                    Refl -> case shiftKindThinTypeLocal th13 of
                        Refl -> case shiftTyThinAppend th1 th13 a of
                            Refl -> case liftThinNZero (appendThin th1 th13) of
                                Refl -> case liftThinNZero (appendThin th th'3) of
                                    Refl -> case shEq Zero a of
                                        Refl -> case shiftTyThinAppend th th'3 a of
                                            Refl -> case eraseShiftEThinClosed th13 e1 cu1 of
                                                Refl ->
                                                    MkEntWitness
                                                        w3
                                                        th'3
                                                        (shiftEThin th13 e1)
                                                        (shiftTyThin th13 a1)
                                                        ww'3
                                                        hk3
                                                        de3
                                                        ns1
                                                        eq3
                                                        er1

-- | Strengthen an 'EntWitness' back across a single top coercion insertion.
entWitnessStrengthenTop ::
    foreach (a :: Ty) (b :: Ty) (w :: List Entry) ->
    WfEntry sig w (ECoer a b) ->
    TyEq sig w a b ->
    EntWitness sig (ECoer a b : w) (shiftTy Zero t) u ->
    EntWitness sig w t u
entWitnessStrengthenTop a b w we eq (MkEntWitness w1 th1 e1 a1 ww1 hk1 de1 ns1 eq1 er1) =
    MkEntWitness w1 (Zero : th1) e1 a1 (worldWkComp (worldWkTop a b w we eq) ww1) hk1 de1 ns1 eq1 er1

-- | Strengthen an 'EntWitness' back across an arbitrary 'WorldWk' by left composition.
entWitnessStrengthenWk ::
    foreach (a :: Ty) ->
    WorldWk sig th w w' ->
    EntWitness sig w' (shiftTyThin th a) u ->
    EntWitness sig w a u
entWitnessStrengthenWk a ww (MkEntWitness w1 th1 e1 a1 ww1 hk1 de1 ns1 eq1 er1) =
    case worldWkThin ww of
        Is th -> case shiftTyThinAppend th th1 a of
            Refl -> MkEntWitness w1 (appendThin th th1) e1 a1 (worldWkComp ww ww1) hk1 de1 ns1 eq1 er1

-- | Transport an 'EntWitness' along 'TyEq'.
entWitnessCastTyEq ::
    foreach (sig :: Sig) (w :: List Entry) (a :: Ty) (b :: Ty) ->
    FunExtWorld sig w ->
    TyEq sig w a b ->
    EntWitness sig w a u ->
    EntWitness sig w b u
entWitnessCastTyEq sig w a b fw eqAB (MkEntWitness w1 th1 e1 a1 ww1 hk1 de1 ns1 eq1 er1) =
    let cc = worldCoerCtx fw
        fw1 = worldWkTarget sig w fw ww1
        cc1 = worldCoerCtx fw1
        eqAB1 = tyEqWk sig w w1 th1 a b cc (worldWkToCoerWk ww1) eqAB
     in MkEntWitness w1 th1 e1 a1 ww1 hk1 de1 ns1 (tyEqTrans sig w1 a1 (shiftTyThin th1 a) (shiftTyThin th1 b) cc1 eq1 eqAB1) er1

-- | Weaken an 'Ent' pair across any semantic world weakening.
entWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (a :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    (relA w a u1 u2 -> relA w' (shiftTyThin th a) u1 u2) ->
    Ent sig relA w a u1 u2 ->
    Ent sig relA w' (shiftTyThin th a) u1 u2
entWk sig w w' th a u1 u2 fw ww wkRel (MkEnt ew1 ew2 r) =
    MkEnt (entWitnessWk sig w w' th a u1 fw ww ew1) (entWitnessWk sig w w' th a u2 fw ww ew2) (wkRel r)

-- | Strengthen an 'Ent' pair back across a single top coercion insertion.
entStrengthenTop ::
    foreach (a :: Ty) (b :: Ty) (w :: List Entry) ->
    WfEntry sig w (ECoer a b) ->
    TyEq sig w a b ->
    (relA (ECoer a b : w) (shiftTy Zero t) u1 u2 -> relA w t u1 u2) ->
    Ent sig relA (ECoer a b : w) (shiftTy Zero t) u1 u2 ->
    Ent sig relA w t u1 u2
entStrengthenTop a b w we eq strRel (MkEnt ew1 ew2 r) =
    MkEnt (entWitnessStrengthenTop a b w we eq ew1) (entWitnessStrengthenTop a b w we eq ew2) (strRel r)

-- | Symmetry of 'Ent'.
entSym :: (relA w a u1 u2 -> relA w a u2 u1) -> Ent sig relA w a u1 u2 -> Ent sig relA w a u2 u1
entSym symRel (MkEnt ew1 ew2 r) = MkEnt ew2 ew1 (symRel r)

-- | Transport an 'Ent' pair along 'TyEq'.
entCastTyEq ::
    foreach (sig :: Sig) (w :: List Entry) (a :: Ty) (b :: Ty) ->
    FunExtWorld sig w ->
    TyEq sig w a b ->
    (relA w a u1 u2 -> relA w b u1 u2) ->
    Ent sig relA w a u1 u2 ->
    Ent sig relA w b u1 u2
entCastTyEq sig w a b fw eqAB castRel (MkEnt ew1 ew2 r) =
    MkEnt (entWitnessCastTyEq sig w a b fw eqAB ew1) (entWitnessCastTyEq sig w a b fw eqAB ew2) (castRel r)

-- | Helper: canonical ground values are closed, so shifting is the identity.
shiftGroundValOne :: foreach (c :: Nat) (d :: Nat) -> GroundValue dom d arg -> shiftE c arg :~: arg
shiftGroundValOne _ _ (NatValue Zero) = Refl
shiftGroundValOne c d (NatValue (Succ n)) = case shiftGroundValOne c d (NatValue n) of Refl -> Refl
shiftGroundValOne _ _ BoolFalse = Refl
shiftGroundValOne _ _ BoolTrue = Refl

-- | Helper: thinning leaves canonical ground values unchanged.
shiftGroundValThin :: foreach (th :: Thin) (d :: Nat) -> GroundValue dom d arg -> shiftEThin th arg :~: arg
shiftGroundValThin [] _ _ = Refl
shiftGroundValThin (c : cs) d val = case shiftGroundValOne c d val of Refl -> shiftGroundValThin cs d val

-- | Helper: thinning leaves @TCon d@ unchanged.
shiftConThinLocal :: foreach (th :: Thin) (d :: Nat) -> shiftTyThin th (TCon d) :~: TCon d
shiftConThinLocal [] _ = Refl
shiftConThinLocal (_ : cs) d = shiftConThinLocal cs d

-- | Type a canonical ground value in any semantic world.
groundValueInWorld ::
    foreach (sig :: Sig) (w :: List Entry) (d :: Nat) (arg :: Expr) ->
    FunExtWorld sig w ->
    GroundDecl sig dom d ->
    GroundValue dom d arg ->
    HasType sig w arg (TCon d)
groundValueInWorld sig w d arg fw decl val =
    case coerWkFromEmpty w (worldCoerCtx fw) of
        CoerWkFromEmpty th wk ->
            case shiftGroundValThin th d val of
                Refl -> case shiftConThinLocal th d of
                    Refl -> coerWkTy sig [] arg wk (groundValueHasType decl val)

-- | Every canonical ground value yields a diagonal 'Ent' at its ground datatype.
groundEnt ::
    foreach (sig :: Sig) (w :: List Entry) (d :: Nat) (arg :: Expr) ->
    FunExtWorld sig w ->
    GroundDecl sig dom d ->
    GroundValue dom d arg ->
    Ent sig (SemRelGround sig d) w (TCon d) (eraseE arg) (eraseE arg)
groundEnt sig w d arg fw decl val =
    let hkD = groundDeclHasKind decl
        ew = MkEntWitness w [] arg (TCon d) WWId hkD (groundValueInWorld sig w d arg fw decl val) Refl (tyEqRefl sig w (TCon d)) Refl
     in MkEnt ew ew (SRGround (GroundSettlement arg decl val StarRefl StarRefl))
  where
    groundDeclHasKind :: GroundDecl sig dom0 d0 -> HasKind sig w (TCon d0) KType
    groundDeclHasKind (GroundEmptyDecl lk) = KCon lk
    groundDeclHasKind (GroundBoolDecl lk) = KCon lk
    groundDeclHasKind (GroundNatDecl lk) = KCon lk

--------------------------------------------------------------------------------
-- Part 4: Stratified semantic relation S^L_T
--------------------------------------------------------------------------------

-- | Witness that an erased term reduces to some 'ULam'.
type ReachesLam :: Sig -> U -> Type
data ReachesLam sig u where
    MkReachesLam :: foreach (body :: U) -> ParNomStar sig u (ULam body) -> ReachesLam sig u

-- | Ground datatype clause of 'SemRelAt'.
type SemRelGround :: Sig -> Nat -> List Entry -> Ty -> U -> U -> Type
data SemRelGround sig d w t u1 u2 where
    SRGround :: GroundSettlement sig dom d u1 u2 -> SemRelGround sig d w (TCon d) u1 u2

-- | Nominal propositional equality clause of 'SemRelAt' (exact 'erasedRefl').
type SemRelEq :: Sig -> Nat -> List Entry -> Ty -> U -> U -> Type
data SemRelEq sig d w t u1 u2 where
    SREq ::
        forall sig d w u1 u2 kArg l r.
        foreach (k0 :: Ty) ->
        NominalEqDecl sig d ->
        IdxKindF sig (KVal k0) ->
        TyEq sig w k0 kArg ->
        HasKind sig w l (KVal kArg) ->
        HasKind sig w r (KVal kArg) ->
        ParNomStar sig u1 (ErasedRefl d) ->
        ParNomStar sig u2 (ErasedRefl d) ->
        IdxEq sig (KVal k0) (eraseTy l) (eraseTy r) ->
        SemRelEq sig d w (tConApp d [kArg, l, r]) u1 u2

-- | Non-dependent arrow clause of 'SemRelAt'.
type SemRelArr :: Sig -> TermMode -> (List Entry -> Ty -> U -> U -> Type) -> (List Entry -> Ty -> U -> U -> Type) -> List Entry -> Ty -> U -> U -> Type
data SemRelArr sig tm relA relB w t u1 u2 where
    SRArr ::
        ReachesLam sig u1 ->
        ReachesLam sig u2 ->
        ( foreach (w1 :: U) (w2 :: U) ->
          Ent sig relA w a w1 w2 ->
          relB w b (UApp u1 w1) (UApp u2 w2)
        ) ->
        SemRelArr sig tm relA relB w (TArr tm mf mp h1 h2 a b) u1 u2

-- | Dependent Pi clause of 'SemRelAt' (over a ground datatype domain).
type SemRelPi :: Sig -> TermMode -> (List Entry -> Ty -> U -> U -> Type) -> List Entry -> Ty -> U -> U -> Type
data SemRelPi sig tm relB w t u1 u2 where
    SRPi ::
        forall sig tm relB w vis mp d b u1 u2 dom.
        GroundDecl sig dom d ->
        ReachesLam sig u1 ->
        ReachesLam sig u2 ->
        ( foreach (w1 :: U) (w2 :: U) ->
          Ent sig (SemRelGround sig d) w (TCon d) w1 w2 ->
          foreach (arg :: Expr) ->
          GroundValue dom d arg ->
          ParNomStar sig w1 (eraseE arg) ->
          ParNomStar sig w2 (eraseE arg) ->
          relB w (instTm b arg) (UApp u1 w1) (UApp u2 w2)
        ) ->
        SemRelPi sig tm relB w (TPi tm vis mp (TCon d) b) u1 u2

-- | Coercion-arrow clause of 'SemRelAt'.
type SemRelCoArr :: Sig -> (List Entry -> Ty -> U -> U -> Type) -> List Entry -> Ty -> U -> U -> Type
data SemRelCoArr sig relB w t u1 u2 where
    SRCoArr ::
        NoVarU Zero (eraseTy b) ->
        ReachesLam sig u1 ->
        ReachesLam sig u2 ->
        ( forall th w'.
          WorldWk sig th w w' ->
          TyEq sig w' (shiftTyThin th l) (shiftTyThin th r) ->
          foreach (c :: Co) ->
          CoHas sig w' c (shiftTyThin th l) (shiftTyThin th r) ->
          foreach (z :: U) ->
          ClosedU z ->
          relB w' (instCo (shiftTyThin (liftThin th) b) c) (UApp u1 z) (UApp u2 z)
        ) ->
        SemRelCoArr sig relB w (TCoArr k1 k2 l r b) u1 u2

-- | Empty clause of 'SemRelAt' for shapes outside fragment F value types.
type SemRelEmpty :: List Entry -> Ty -> U -> U -> Type
data SemRelEmpty w t u1 u2

-- | Stratified semantic relation @S^L_T(u1, u2)@ indexed by 'TyShape'.
type family SemRelAt (sig :: Sig) (sh :: TyShape) :: List Entry -> Ty -> U -> U -> Type where
    SemRelAt sig (ShCon d) = SemRelGround sig d
    SemRelAt sig (ShApp (ShApp (ShApp (ShCon d) _) ShLeaf) ShLeaf) = SemRelEq sig d
    SemRelAt sig (ShArr tm _ _ shA shB) = SemRelArr sig tm (SemRelAt sig shA) (SemRelAt sig shB)
    SemRelAt sig (ShPi tm _ _ _ shB) = SemRelPi sig tm (SemRelAt sig shB)
    SemRelAt sig (ShCoArr _ _ shB) = SemRelCoArr sig (SemRelAt sig shB)
    SemRelAt _ _ = SemRelEmpty

-- | Single-point view of an inhabited 'ShApp' clause of 'SemRelAt'.
type EqShapeView :: Sig -> TyShape -> TyShape -> List Entry -> Ty -> U -> U -> Type
data EqShapeView sig shF shA w t u1 u2 where
    IsEqShape ::
        forall sig w t u1 u2.
        foreach (d :: Nat) (shK :: TyShape) ->
        SemRelEq sig d w t u1 u2 ->
        EqShapeView sig (ShApp (ShApp (ShCon d) shK) ShLeaf) ShLeaf w t u1 u2

-- | Eliminate all uninhabited 'ShApp' shapes once so every lemma dispatches linearly.
viewEqShape ::
    foreach (sig :: Sig) (shF :: TyShape) (shA :: TyShape) (w :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) ->
    SemRelAt sig (ShApp shF shA) w t u1 u2 ->
    EqShapeView sig shF shA w t u1 u2
viewEqShape _ (ShApp (ShApp (ShCon d) shK) ShLeaf) ShLeaf _ _ _ _ sr = IsEqShape d shK sr
viewEqShape _ ShLeaf _ _ _ _ _ sr = case sr of {}
viewEqShape _ ShMatchTy _ _ _ _ _ sr = case sr of {}
viewEqShape _ ShMultTy _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShCon _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShArr _ _ _ _ _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShPi _ _ _ _ _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShCoArr _ _ _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ ShOther _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp ShLeaf _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp ShMatchTy _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp ShMultTy _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShCon _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShArr _ _ _ _ _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShPi _ _ _ _ _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShCoArr _ _ _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp ShOther _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp ShLeaf _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp ShMatchTy _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp ShMultTy _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShApp _ _) _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShArr _ _ _ _ _) _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShPi _ _ _ _ _) _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCoArr _ _ _) _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp ShOther _) _) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShMatchTy) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShMultTy) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) (ShCon _)) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) (ShApp _ _)) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) (ShArr _ _ _ _ _)) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) (ShPi _ _ _ _ _)) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) (ShCoArr _ _ _)) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShOther) _ _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) ShMatchTy _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) ShMultTy _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) (ShCon _) _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) (ShApp _ _) _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) (ShArr _ _ _ _ _) _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) (ShPi _ _ _ _ _) _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) (ShCoArr _ _ _) _ _ _ _ sr = case sr of {}
viewEqShape _ (ShApp (ShApp (ShCon _) _) ShLeaf) ShOther _ _ _ _ sr = case sr of {}

-- | One-sided semantic relation @S^L_T(u1, u2)@ in a semantic world @w@.
type SemRel :: Sig -> List Entry -> Ty -> U -> U -> Type
data SemRel sig w t u1 u2 where
    MkSemRel ::
        forall sig w t u1 u2.
        foreach (sh :: TyShape) ->
        tyShape t :~: sh ->
        SemRelAt sig sh w t u1 u2 ->
        SemRel sig w t u1 u2

-- | The semantic relation at the empty datatype @E@ is uninhabited.
semRelEmptyVoid :: GroundDecl sig EmptyDatatype d -> SemRel sig w (TCon d) u1 u2 -> Void
semRelEmptyVoid decl (MkSemRel _ Refl (SRGround (GroundSettlement _ decl2 val _ _))) =
    case groundDeclUnique decl decl2 of
        Refl -> case val of {}

--------------------------------------------------------------------------------
-- Part 5: Lemma 1 (Canonical trees and Nat field relation)
--------------------------------------------------------------------------------

-- | Inductive Nat field relation @N(u1, u2)@ of Lemma 1.
type NatFieldRel :: Sig -> Nat -> U -> U -> Type
data NatFieldRel sig d u1 u2 where
    NFRZero ::
        ParNomStar sig u1 (UCon (Succ d) Zero []) ->
        ParNomStar sig u2 (UCon (Succ d) Zero []) ->
        NatFieldRel sig d u1 u2
    NFRSucc ::
        foreach (v1 :: U) (v2 :: U) ->
        ParNomStar sig u1 (UCon (Succ d) (Succ Zero) [v1]) ->
        ParNomStar sig u2 (UCon (Succ d) (Succ Zero) [v2]) ->
        NatFieldRel sig d v1 v2 ->
        NatFieldRel sig d u1 u2

-- | Lift multi-step nominal reduction inside a unary constructor argument.
parNomStarCon1 :: foreach (tag :: Nat) (con :: Nat) -> ParNomStar sig v1 v2 -> ParNomStar sig (UCon tag con [v1]) (UCon tag con [v2])
parNomStarCon1 _ _ StarRefl = StarRefl
parNomStarCon1 tag con (StarStep p rest) = StarStep (PNCon (PNCons p PNNil)) (parNomStarCon1 tag con rest)

-- | Lemma 1 (direction 1): the inductive 'NatFieldRel' implies 'SemRelGround' at @Nat@.
natFieldRelToSemRel ::
    foreach (sig :: Sig) (d :: Nat) ->
    GroundDecl sig NatDatatype d ->
    NatFieldRel sig d u1 u2 ->
    SemRelGround sig d w (TCon d) u1 u2
natFieldRelToSemRel _ d decl (NFRZero r1 r2) =
    SRGround (GroundSettlement (natValue d Zero) decl (NatValue Zero) r1 r2)
natFieldRelToSemRel sig d decl (NFRSucc _ _ r1 r2 rest) =
    case natFieldRelToSemRel sig d decl rest of
        SRGround (GroundSettlement _ decl' val s1 s2) ->
            case groundDeclUnique decl decl' of
                Refl -> case val of
                    NatValue n ->
                        SRGround
                            ( GroundSettlement
                                (natValue d (Succ n))
                                decl
                                (NatValue (Succ n))
                                (starTrans r1 (parNomStarCon1 (Succ d) (Succ Zero) s1))
                                (starTrans r2 (parNomStarCon1 (Succ d) (Succ Zero) s2))
                            )

-- | Lemma 1 (direction 2): 'SemRelGround' at @Nat@ implies the inductive 'NatFieldRel'.
semRelToNatFieldRel ::
    foreach (sig :: Sig) (d :: Nat) ->
    GroundDecl sig NatDatatype d ->
    SemRelGround sig d w (TCon d) u1 u2 ->
    NatFieldRel sig d u1 u2
semRelToNatFieldRel _ d decl (SRGround (GroundSettlement _ decl' val r1 r2)) =
    case groundDeclUnique decl decl' of
        Refl -> go d val r1 r2
  where
    go ::
        foreach (d0 :: Nat) ->
        GroundValue NatDatatype d0 e ->
        ParNomStar sig u1 (eraseE e) ->
        ParNomStar sig u2 (eraseE e) ->
        NatFieldRel sig d0 u1 u2
    go _ (NatValue Zero) s1 s2 = NFRZero s1 s2
    go d0 (NatValue (Succ n)) s1 s2 =
        NFRSucc (eraseE (natValue d0 n)) (eraseE (natValue d0 n)) s1 s2 (go d0 (NatValue n) StarRefl StarRefl)

-- | Two canonical ground values whose erasures are nominally joinable are syntactically equal.
groundValueEqFromJoin ::
    foreach (d :: Nat) ->
    GroundValue dom d e1 ->
    GroundValue dom d e2 ->
    JoinNom sig (eraseE e1) (eraseE e2) ->
    e1 :~: e2
groundValueEqFromJoin _ BoolFalse BoolFalse _ = Refl
groundValueEqFromJoin _ BoolTrue BoolTrue _ = Refl
groundValueEqFromJoin _ BoolFalse BoolTrue j = case conJoinNom [] [] j of {}
groundValueEqFromJoin _ BoolTrue BoolFalse j = case conJoinNom [] [] j of {}
groundValueEqFromJoin _ (NatValue Zero) (NatValue Zero) _ = Refl
groundValueEqFromJoin d (NatValue Zero) (NatValue (Succ n)) j = case conJoinNom [] [eraseE (natValue d n)] j of {}
groundValueEqFromJoin d (NatValue (Succ m)) (NatValue Zero) j = case conJoinNom [eraseE (natValue d m)] [] j of {}
groundValueEqFromJoin d (NatValue (Succ m)) (NatValue (Succ n)) j =
    case conJoinNom [eraseE (natValue d m)] [eraseE (natValue d n)] j of
        ConJoinNom (ACons2 jmn ANil2) ->
            case groundValueEqFromJoin d (NatValue m) (NatValue n) jmn of
                Refl -> Refl

--------------------------------------------------------------------------------
-- Part 6: Lemma 2 (Expansion under ParNomStar)
--------------------------------------------------------------------------------

-- | Lemma 2 (left expansion) on 'SemRelAt'.
semRelExpandLeftAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t :: Ty) (u0 :: U) (u1 :: U) (u2 :: U) ->
    ParNomStar sig u0 u1 ->
    SemRelAt sig sh w t u1 u2 ->
    SemRelAt sig sh w t u0 u2
semRelExpandLeftAt _ (ShCon _) _ _ _ _ _ red (SRGround (GroundSettlement v decl val r1 r2)) =
    SRGround (GroundSettlement v decl val (starTrans red r1) r2)
semRelExpandLeftAt sig (ShApp shF shA) w t _ u1 u2 red sr =
    case viewEqShape sig shF shA w t u1 u2 sr of
        IsEqShape _ _ (SREq k0 nd ik eqK kl kr r1 r2 ie) ->
            SREq k0 nd ik eqK kl kr (starTrans red r1) r2 ie
semRelExpandLeftAt sig (ShArr _ _ _ _ shB) w (TArr _ _ _ _ _ _ b) u0 u1 u2 red (SRArr (MkReachesLam b1 r1) l2 appFn) =
    SRArr
        (MkReachesLam b1 (starTrans red r1))
        l2
        (\w1 w2 ent -> semRelExpandLeftAt sig shB w b (UApp u0 w1) (UApp u1 w1) (UApp u2 w2) (parNomStarAppLeft w1 red) (appFn w1 w2 ent))
semRelExpandLeftAt sig (ShPi _ _ _ _ shB) w (TPi _ _ _ _ b) u0 u1 u2 red (SRPi decl (MkReachesLam b1 r1) l2 appFn) =
    SRPi
        decl
        (MkReachesLam b1 (starTrans red r1))
        l2
        (\w1 w2 ent arg val p1 p2 -> semRelExpandLeftAt sig shB w (instTm b arg) (UApp u0 w1) (UApp u1 w1) (UApp u2 w2) (parNomStarAppLeft w1 red) (appFn w1 w2 ent arg val p1 p2))
semRelExpandLeftAt sig (ShCoArr _ _ shB) w (TCoArr _ _ _ _ b) u0 u1 u2 red (SRCoArr nv (MkReachesLam b1 r1) l2 appFn) =
    SRCoArr
        nv
        (MkReachesLam b1 (starTrans red r1))
        l2
        ( \ww lr c dc z cz ->
            case worldWkThin ww of
                Is th -> case worldWkTargetCtx w ww of
                    Is w' ->
                        semRelExpandLeftAt sig shB w' (instCo (shiftTyThin (liftThin th) b) c) (UApp u0 z) (UApp u1 z) (UApp u2 z) (parNomStarAppLeft z red) (appFn ww lr c dc z cz)
        )
semRelExpandLeftAt _ ShLeaf _ _ _ _ _ _ sr = case sr of {}
semRelExpandLeftAt _ ShMatchTy _ _ _ _ _ _ sr = case sr of {}
semRelExpandLeftAt _ ShMultTy _ _ _ _ _ _ sr = case sr of {}
semRelExpandLeftAt _ ShOther _ _ _ _ _ _ sr = case sr of {}

-- | Lemma 2 (left expansion) on 'SemRel'.
semRelExpandLeft ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) (u0 :: U) (u1 :: U) (u2 :: U) ->
    ParNomStar sig u0 u1 ->
    SemRel sig w t u1 u2 ->
    SemRel sig w t u0 u2
semRelExpandLeft sig w t u0 u1 u2 red (MkSemRel sh eqSh sr) =
    MkSemRel sh eqSh (semRelExpandLeftAt sig sh w t u0 u1 u2 red sr)

--------------------------------------------------------------------------------
-- Part 7: Lemma 3 (PER: Symmetry and Transitivity) and Right Expansion
--------------------------------------------------------------------------------

-- | Lemma 3 (symmetry) on 'SemRelAt'.
semRelSymAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) ->
    SemRelAt sig sh w t u1 u2 ->
    SemRelAt sig sh w t u2 u1
semRelSymAt _ (ShCon _) _ _ _ _ (SRGround (GroundSettlement v decl val r1 r2)) =
    SRGround (GroundSettlement v decl val r2 r1)
semRelSymAt sig (ShApp shF shA) w t u1 u2 sr =
    case viewEqShape sig shF shA w t u1 u2 sr of
        IsEqShape _ _ (SREq k0 nd ik eqK kl kr r1 r2 ie) ->
            SREq k0 nd ik eqK kl kr r2 r1 ie
semRelSymAt sig (ShArr _ _ _ shA shB) w (TArr _ _ _ _ _ a b) u1 u2 (SRArr l1 l2 appFn) =
    SRArr
        l2
        l1
        ( \w1 w2 ent ->
            semRelSymAt
                sig
                shB
                w
                b
                (UApp u1 w2)
                (UApp u2 w1)
                (appFn w2 w1 (entSym (semRelSymAt sig shA w a w1 w2) ent))
        )
semRelSymAt sig (ShPi _ _ _ _ shB) w (TPi _ _ _ (TCon d) b) u1 u2 (SRPi decl l1 l2 appFn) =
    SRPi
        decl
        l2
        l1
        ( \w1 w2 ent arg val p1 p2 ->
            semRelSymAt
                sig
                shB
                w
                (instTm b arg)
                (UApp u1 w2)
                (UApp u2 w1)
                (appFn w2 w1 (entSym (semRelSymAt sig (ShCon d) w (TCon d) w1 w2) ent) arg val p2 p1)
        )
semRelSymAt sig (ShCoArr _ _ shB) w (TCoArr _ _ _ _ b) u1 u2 (SRCoArr nv l1 l2 appFn) =
    SRCoArr
        nv
        l2
        l1
        ( \ww lr c dc z cz ->
            case worldWkThin ww of
                Is th -> case worldWkTargetCtx w ww of
                    Is w' ->
                        semRelSymAt sig shB w' (instCo (shiftTyThin (liftThin th) b) c) (UApp u1 z) (UApp u2 z) (appFn ww lr c dc z cz)
        )
semRelSymAt _ ShLeaf _ _ _ _ sr = case sr of {}
semRelSymAt _ ShMatchTy _ _ _ _ sr = case sr of {}
semRelSymAt _ ShMultTy _ _ _ _ sr = case sr of {}
semRelSymAt _ ShOther _ _ _ _ sr = case sr of {}

-- | Lemma 3 (symmetry) on 'SemRel'.
semRelSym ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) ->
    SemRel sig w t u1 u2 ->
    SemRel sig w t u2 u1
semRelSym sig w t u1 u2 (MkSemRel sh eqSh sr) = MkSemRel sh eqSh (semRelSymAt sig sh w t u1 u2 sr)

-- | Lemma 2 (right expansion) on 'SemRelAt'.
semRelExpandRightAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t :: Ty) (u1 :: U) (u0 :: U) (u2 :: U) ->
    ParNomStar sig u0 u2 ->
    SemRelAt sig sh w t u1 u2 ->
    SemRelAt sig sh w t u1 u0
semRelExpandRightAt sig sh w t u1 u0 u2 red sr =
    semRelSymAt sig sh w t u0 u1 (semRelExpandLeftAt sig sh w t u0 u2 u1 red (semRelSymAt sig sh w t u1 u2 sr))

-- | Lemma 2 (right expansion) on 'SemRel'.
semRelExpandRight ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) (u1 :: U) (u0 :: U) (u2 :: U) ->
    ParNomStar sig u0 u2 ->
    SemRel sig w t u1 u2 ->
    SemRel sig w t u1 u0
semRelExpandRight sig w t u1 u0 u2 red sr =
    semRelSym sig w t u0 u1 (semRelExpandLeft sig w t u0 u2 u1 red (semRelSym sig w t u1 u2 sr))

-- | Lemma 3 (transitivity) on 'SemRelAt' using the diagonal middle entry @(w2, w2)@.
semRelTransAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) (u3 :: U) ->
    SemRelAt sig sh w t u1 u2 ->
    SemRelAt sig sh w t u2 u3 ->
    SemRelAt sig sh w t u1 u3
semRelTransAt sig (ShCon d) _ _ _ u2 _ (SRGround (GroundSettlement v1 decl1 val1 r1 r2a)) (SRGround (GroundSettlement _ decl2 val2 r2b r3)) =
    case groundDeclUnique decl1 decl2 of
        Refl -> case groundValueEqFromJoin d val1 val2 (confluenceNom sig u2 r2a r2b) of
            Refl -> SRGround (GroundSettlement v1 decl1 val1 r1 r3)
semRelTransAt sig (ShApp shF shA) w t u1 u2 u3 sr12 sr23 =
    case viewEqShape sig shF shA w t u1 u2 sr12 of
        IsEqShape _ _ (SREq k0 nd ik eqK kl kr r1 _ ie) ->
            case sr23 of
                SREq _ _ _ _ _ _ _ r3 _ -> SREq k0 nd ik eqK kl kr r1 r3 ie
semRelTransAt sig (ShArr _ _ _ shA shB) w (TArr _ _ _ _ _ a b) u1 u2 u3 (SRArr l1 _ fn12) (SRArr _ l3 fn23) =
    SRArr
        l1
        l3
        ( \w1 w2 ent@(MkEnt _ ew2 relW) ->
            let relW22 = semRelTransAt sig shA w a w2 w1 w2 (semRelSymAt sig shA w a w1 w2 relW) relW
                ent22 = MkEnt ew2 ew2 relW22
             in semRelTransAt sig shB w b (UApp u1 w1) (UApp u2 w2) (UApp u3 w2) (fn12 w1 w2 ent) (fn23 w2 w2 ent22)
        )
semRelTransAt sig (ShPi _ _ _ _ shB) w (TPi _ _ _ (TCon d) b) u1 u2 u3 (SRPi decl l1 _ fn12) (SRPi decl2 _ l3 fn23) =
    case groundDeclUnique decl decl2 of
        Refl ->
            SRPi
                decl
                l1
                l3
                ( \w1 w2 ent@(MkEnt _ ew2 relW) arg val p1 p2 ->
                    let relW22 = semRelTransAt sig (ShCon d) w (TCon d) w2 w1 w2 (semRelSymAt sig (ShCon d) w (TCon d) w1 w2 relW) relW
                        ent22 = MkEnt ew2 ew2 relW22
                     in semRelTransAt sig shB w (instTm b arg) (UApp u1 w1) (UApp u2 w2) (UApp u3 w2) (fn12 w1 w2 ent arg val p1 p2) (fn23 w2 w2 ent22 arg val p2 p2)
                )
semRelTransAt sig (ShCoArr _ _ shB) w (TCoArr _ _ _ _ b) u1 u2 u3 (SRCoArr nv l1 _ fn12) (SRCoArr _ _ l3 fn23) =
    SRCoArr
        nv
        l1
        l3
        ( \ww lr c dc z cz ->
            case worldWkThin ww of
                Is th -> case worldWkTargetCtx w ww of
                    Is w' ->
                        semRelTransAt sig shB w' (instCo (shiftTyThin (liftThin th) b) c) (UApp u1 z) (UApp u2 z) (UApp u3 z) (fn12 ww lr c dc z cz) (fn23 ww lr c dc z cz)
        )
semRelTransAt _ ShLeaf _ _ _ _ _ sr _ = case sr of {}
semRelTransAt _ ShMatchTy _ _ _ _ _ sr _ = case sr of {}
semRelTransAt _ ShMultTy _ _ _ _ _ sr _ = case sr of {}
semRelTransAt _ ShOther _ _ _ _ _ sr _ = case sr of {}

-- | Lemma 3 (transitivity) on 'SemRel'.
semRelTrans ::
    foreach (sig :: Sig) (w :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) (u3 :: U) ->
    SemRel sig w t u1 u2 ->
    SemRel sig w t u2 u3 ->
    SemRel sig w t u1 u3
semRelTrans sig w t u1 u2 u3 (MkSemRel sh Refl sr12) (MkSemRel _ Refl sr23) =
    MkSemRel sh Refl (semRelTransAt sig sh w t u1 u2 u3 sr12 sr23)

--------------------------------------------------------------------------------
-- Part 8: Lemma 7 (World weakening and strengthening)
--------------------------------------------------------------------------------

-- | Helper: thinning distributes through 'TApp'.
shiftAppThinLocal :: foreach (th :: Thin) (f :: Ty) (a :: Ty) -> shiftTyThin th (TApp f a) :~: TApp (shiftTyThin th f) (shiftTyThin th a)
shiftAppThinLocal [] _ _ = Refl
shiftAppThinLocal (c : cs) f a = shiftAppThinLocal cs (shiftTy c f) (shiftTy c a)

-- | Helper: thinning distributes through 'TArr'.
shiftArrThinLocal ::
    foreach (th :: Thin) (tm :: TermMode) (mf :: Ty) (mp :: Ty) (h1 :: Ty) (h2 :: Ty) (a :: Ty) (b :: Ty) ->
    shiftTyThin th (TArr tm mf mp h1 h2 a b) :~: TArr tm (shiftTyThin th mf) (shiftTyThin th mp) (shiftTyThin th h1) (shiftTyThin th h2) (shiftTyThin th a) (shiftTyThin th b)
shiftArrThinLocal [] _ _ _ _ _ _ _ = Refl
shiftArrThinLocal (c : cs) tm mf mp h1 h2 a b = shiftArrThinLocal cs tm (shiftTy c mf) (shiftTy c mp) (shiftTy c h1) (shiftTy c h2) (shiftTy c a) (shiftTy c b)

-- | Helper: thinning distributes through 'TPi'.
shiftPiThinLocal ::
    foreach (th :: Thin) (tm :: TermMode) (vis :: RetVis) (mp :: Ty) (a :: Ty) (b :: Ty) ->
    shiftTyThin th (TPi tm vis mp a b) :~: TPi tm vis (shiftTyThin th mp) (shiftTyThin th a) (shiftTyThin (liftThin th) b)
shiftPiThinLocal [] _ _ _ _ _ = Refl
shiftPiThinLocal (c : cs) tm vis mp a b = shiftPiThinLocal cs tm vis (shiftTy c mp) (shiftTy c a) (shiftTy (Succ c) b)

-- | Helper: thinning distributes through 'TCoArr'.
shiftCoArrThinLocal ::
    foreach (th :: Thin) (k1 :: Kind) (k2 :: Kind) (l :: Ty) (r :: Ty) (b :: Ty) ->
    shiftTyThin th (TCoArr k1 k2 l r b) :~: TCoArr (shiftKindThin th k1) (shiftKindThin th k2) (shiftTyThin th l) (shiftTyThin th r) (shiftTyThin (liftThin th) b)
shiftCoArrThinLocal [] _ _ _ _ _ = Refl
shiftCoArrThinLocal (c : cs) k1 k2 l r b = shiftCoArrThinLocal cs (shiftKind c k1) (shiftKind c k2) (shiftTy c l) (shiftTy c r) (shiftTy (Succ c) b)

-- | Helper: 'liftThin' distributes over 'appendThin'.
liftThinAppendLocal :: foreach (th1 :: Thin) (th2 :: Thin) -> liftThin (appendThin th1 th2) :~: appendThin (liftThin th1) (liftThin th2)
liftThinAppendLocal [] _ = Refl
liftThinAppendLocal (_ : cs) th2 = case liftThinAppendLocal cs th2 of Refl -> Refl

-- | Helper: @liftThinN (Succ Zero) th :~: liftThin th@.
liftThinNOne :: foreach (th :: Thin) -> liftThinN (Succ Zero) th :~: liftThin th
liftThinNOne th = case liftThinNSucc Zero th of
    Refl -> case liftThinNZero th of Refl -> Refl

-- | Helper: closed fragment-F index type is invariant under thinning.
idxKindTyShiftThin :: foreach (th :: Thin) -> IdxKindF sig (KVal k0) -> shiftTyThin th k0 :~: k0
idxKindTyShiftThin [] _ = Refl
idxKindTyShiftThin (c : cs) ik = case idxKindTyShiftOne c ik of Refl -> idxKindTyShiftThin cs ik
  where
    idxKindTyShiftOne :: foreach (c0 :: Nat) -> IdxKindF sig (KVal t0) -> shiftTy c0 t0 :~: t0
    idxKindTyShiftOne _ (IKFData _) = Refl
    idxKindTyShiftOne _ (IKFFun _ _) = Refl
    idxKindTyShiftOne _ IKFMatch = Refl
    idxKindTyShiftOne _ IKFMult = Refl

-- | Helper: thinning distributes across a 3-argument equality spine @tConApp d [kArg, l, r]@.
shiftEqSpineThin ::
    foreach (th :: Thin) (d :: Nat) (kArg :: Ty) (l :: Ty) (r :: Ty) ->
    shiftTyThin th (tConApp d [kArg, l, r]) :~: tConApp d [shiftTyThin th kArg, shiftTyThin th l, shiftTyThin th r]
shiftEqSpineThin th d kArg l r =
    case shiftAppThinLocal th (TApp (TApp (TCon d) kArg) l) r of
        Refl -> case shiftAppThinLocal th (TApp (TCon d) kArg) l of
            Refl -> case shiftAppThinLocal th (TCon d) kArg of
                Refl -> case shiftConThinLocal th d of Refl -> Refl

-- | Helper: injectivity of 'shiftTy' at one cutoff.
shiftTyInjLocal :: foreach (c :: Nat) (t1 :: Ty) (t2 :: Ty) -> shiftTy c t1 :~: shiftTy c t2 -> t1 :~: t2
shiftTyInjLocal c t1 t2 eq =
    let dummy = coerRepl (CoRefl unitBody)
     in case substShiftTy c dummy t1 of
            Refl -> case substShiftTy c dummy t2 of
                Refl -> case eq of Refl -> Refl

-- | Helper: inversion of @shiftTy c t = TArr tm mf mp h1 h2 a b@.
type IsArrLocal :: Nat -> Ty -> TermMode -> Ty -> Ty -> Ty -> Ty -> Ty -> Ty -> Type
data IsArrLocal c t tm mf mp h1 h2 a b where
    IsArrLocal ::
        forall c t.
        foreach (tm0 :: TermMode) (mf0 :: Ty) (mp0 :: Ty) (h10 :: Ty) (h20 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        t :~: TArr tm0 mf0 mp0 h10 h20 a0 b0 ->
        IsArrLocal c t tm0 (shiftTy c mf0) (shiftTy c mp0) (shiftTy c h10) (shiftTy c h20) (shiftTy c a0) (shiftTy c b0)

-- | If @shiftTy c t@ is a 'TArr', then @t@ is a 'TArr'.
shiftTyArrInvLocal :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TArr tm mf mp h1 h2 a b -> IsArrLocal c t tm mf mp h1 h2 a b
shiftTyArrInvLocal _ (TArr tm0 mf0 mp0 h10 h20 a0 b0) Refl = IsArrLocal tm0 mf0 mp0 h10 h20 a0 b0 Refl
shiftTyArrInvLocal _ (TTm _) eq = case eq of {}
shiftTyArrInvLocal _ (TPro _ _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TVar _) eq = case eq of {}
shiftTyArrInvLocal _ TMultOne eq = case eq of {}
shiftTyArrInvLocal _ TMultMany eq = case eq of {}
shiftTyArrInvLocal _ (TMultMul _ _) eq = case eq of {}
shiftTyArrInvLocal _ TMatchability eq = case eq of {}
shiftTyArrInvLocal _ TMultiplicity eq = case eq of {}
shiftTyArrInvLocal _ (TCon _) eq = case eq of {}
shiftTyArrInvLocal _ (TApp _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TSolo _) eq = case eq of {}
shiftTyArrInvLocal _ (TPrim _) eq = case eq of {}
shiftTyArrInvLocal _ (TAll _ _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TExists _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TCApp _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TCast _ _) eq = case eq of {}
shiftTyArrInvLocal _ (THidden _) eq = case eq of {}
shiftTyArrInvLocal _ (TFam _ _) eq = case eq of {}
shiftTyArrInvLocal _ TSize eq = case eq of {}
shiftTyArrInvLocal _ TExtSize eq = case eq of {}
shiftTyArrInvLocal _ TSize0 eq = case eq of {}
shiftTyArrInvLocal _ (TSizeUp _) eq = case eq of {}
shiftTyArrInvLocal _ (TSizeMax _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TSizeFin _) eq = case eq of {}
shiftTyArrInvLocal _ TSizeInfty eq = case eq of {}
shiftTyArrInvLocal _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TSizeSub _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TSizeArr _ _) eq = case eq of {}
shiftTyArrInvLocal _ TSort eq = case eq of {}
shiftTyArrInvLocal _ (TTypeHead _ _) eq = case eq of {}
shiftTyArrInvLocal _ TLevity eq = case eq of {}
shiftTyArrInvLocal _ (TLevVal _) eq = case eq of {}
shiftTyArrInvLocal _ TRuntimeRep eq = case eq of {}
shiftTyArrInvLocal _ (TRepBoxed _) eq = case eq of {}
shiftTyArrInvLocal _ (TRepScalar _) eq = case eq of {}
shiftTyArrInvLocal _ (TRepTuple _) eq = case eq of {}
shiftTyArrInvLocal _ (TRepSum _) eq = case eq of {}
shiftTyArrInvLocal _ (TStatePrim _) eq = case eq of {}
shiftTyArrInvLocal _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyArrInvLocal _ (TUnboxedSum _ _) eq = case eq of {}

-- | Strengthen @TyEq wm (shiftTy c k0) (shiftTy c kArg)@ when @k0@ is a closed fragment-F index kind.
tyEqStrengthenIdxKindF ::
    foreach (sig :: Sig) (c :: Nat) (a :: Ty) (b :: Ty) (w :: List Entry) (wm :: List Entry) (k0 :: Ty) (kArg :: Ty) ->
    FunExtWorld sig w ->
    CoerWk [c] w wm ->
    IdxKindF sig (KVal k0) ->
    TyEq sig wm (shiftTy c k0) (shiftTy c kArg) ->
    TyEq sig w k0 kArg
tyEqStrengthenIdxKindF sig c _ _ w _ (TCon d) kArg _ _ (IKFData _) (MkTyEq _ Refl eq2 TEqExact) =
    case shiftTyInjLocal c kArg (TCon d) (case eq2 of Refl -> Refl) of
        Refl -> tyEqRefl sig w (TCon d)
tyEqStrengthenIdxKindF sig c _ _ w _ TMatchability kArg _ _ IKFMatch (MkTyEq _ Refl eq2 TEqExact) =
    case shiftTyInjLocal c kArg TMatchability (case eq2 of Refl -> Refl) of
        Refl -> tyEqRefl sig w TMatchability
tyEqStrengthenIdxKindF sig c _ _ w _ TMultiplicity kArg _ _ IKFMult (MkTyEq _ Refl eq2 TEqExact) =
    case shiftTyInjLocal c kArg TMultiplicity (case eq2 of Refl -> Refl) of
        Refl -> tyEqRefl sig w TMultiplicity
tyEqStrengthenIdxKindF sig c _ _ w _ (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany _ _ (TCon d1) (TCon d2)) kArg fw wk1 (IKFFun _ _) (MkTyEq _ Refl eq2 (TEqArr (TEqLeaf _ smf lrMf) (TEqLeaf _ smp lrMp) TEqExact TEqExact)) =
    case shiftTyArrInvLocal c kArg Refl of
        IsArrLocal _ mf0 mp0 h10 h20 a0 b0 Refl ->
            case shiftTyInjLocal c h10 (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) Refl of
                Refl -> case shiftTyInjLocal c h20 (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) Refl of
                    Refl -> case shiftTyInjLocal c a0 (TCon d1) Refl of
                        Refl -> case shiftTyInjLocal c b0 (TCon d2) Refl of
                            Refl -> case tyShapeShift c mf0 of
                                Refl -> case tyShapeShift c mp0 of
                                    Refl ->
                                        let cc = worldCoerCtx fw
                                            lrMf0 = leafStrengthen sig w (TTm (EMatch Unmatchable)) mf0 [c] cc wk1 lrMf
                                            lrMp0 = leafStrengthen sig w TMultMany mp0 [c] cc wk1 lrMp
                                         in MkTyEq
                                                (ShArr ModeL ShLeaf ShLeaf (ShCon d1) (ShCon d2))
                                                Refl
                                                (case (smf, smp, eq2) of (Refl, Refl, _) -> Refl)
                                                (TEqArr (TEqLeaf Refl smf lrMf0) (TEqLeaf Refl smp lrMp0) TEqExact TEqExact)

-- | Strengthen @HasKind wm (shiftTy c l) (KVal (shiftTy c kArg))@ back across one coercion insertion.
strengthenOneKind ::
    foreach (sig :: Sig) (c :: Nat) (w :: List Entry) (wm :: List Entry) (l :: Ty) (kArg :: Ty) ->
    CoerWk [c] w wm ->
    HasKind sig wm (shiftTy c l) (KVal (shiftTy c kArg)) ->
    HasKind sig w l (KVal kArg)
strengthenOneKind sig c w _ l kArg wk1 hk =
    case coerWkStrengthenKind sig w l wk1 hk of
        StrengthenedKindThin (Is k0) eqk hk0 -> case k0 of
            KFun _ _ _ -> case eqk of {}
            KCoFun _ _ _ -> case eqk of {}
            KTy KClassSort _ -> case eqk of {}
            KTy (KClassVal h0) t0 ->
                case shiftTyInjLocal c (TTypeHead SortType (TRepBoxed (TLevVal LevLifted))) h0 (case eqk of Refl -> Refl) of
                    Refl -> case shiftTyInjLocal c kArg t0 (case eqk of Refl -> Refl) of
                        Refl -> hk0

-- | Shifting above @c@ preserves @Neq c x@.
neqShiftAboveLocal :: foreach (c :: Nat) (i :: Nat) (x :: Nat) -> LE (Succ c) i -> Neq c x -> Neq c (shiftVar i x)
neqShiftAboveLocal c _ _ le (NeqGt lt) = case shiftVarLtE (ltLeTrans lt (leTrans (leSuccR (leRefl c)) le)) of Refl -> NeqGt lt
neqShiftAboveLocal _ i x _ (NeqLt lt) = NeqLt (leTrans lt (leShiftVar i x))

-- | Shifting at @i > c@ preserves 'NoVarU c'.
noVarShiftAboveLocal :: foreach (c :: Nat) (i :: Nat) (u :: U) -> LE (Succ c) i -> NoVarU c u -> NoVarU c (shiftU i u)
noVarShiftAboveLocal c i (UVar x) le (NVVar _ neq) = NVVar (Is (shiftVar i x)) (neqShiftAboveLocal c i x le neq)
noVarShiftAboveLocal _ _ (UVisibility _) _ NVVisibility = NVVisibility
noVarShiftAboveLocal _ _ (ULit _) _ NVLit = NVLit
noVarShiftAboveLocal c i (ULam b) le (NVLam nb) = NVLam (noVarShiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAboveLocal c i (UPack w e) le (NVPack nw ne) = NVPack (noVarShiftAboveLocal c i w le nw) (noVarShiftAboveLocal c i e le ne)
noVarShiftAboveLocal c i (UOpen p b) le (NVOpen np nb) = NVOpen (noVarShiftAboveLocal c i p le np) (noVarShiftAboveLocal (Succ (Succ c)) (Succ (Succ i)) b (LESucc (LESucc le)) nb)
noVarShiftAboveLocal c i (UIntAdd _ a b) le (NVIntAdd na nb) = NVIntAdd (noVarShiftAboveLocal c i a le na) (noVarShiftAboveLocal c i b le nb)
noVarShiftAboveLocal c i (UApp f a) le (NVApp nf na) = NVApp (noVarShiftAboveLocal c i f le nf) (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UCon _ _ as) le (NVCon nas) = NVCon (noVarShiftsAboveLocal c i as le nas)
noVarShiftAboveLocal c i (UNode _ _ as) le (NVNode nas) = NVNode (noVarShiftsAboveLocal c i as le nas)
noVarShiftAboveLocal c i (UTyApp f a) le (NVTyApp nf na) = NVTyApp (noVarShiftAboveLocal c i f le nf) (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UBind b) le (NVBind nb) = NVBind (noVarShiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAboveLocal c i (UNom u) le (NVNom nu) = NVNom (noVarShiftAboveLocal c i u le nu)
noVarShiftAboveLocal c i (UCase s alts) le (NVCase ns nal) = NVCase (noVarShiftAboveLocal c i s le ns) (noVarShiftsAboveLocal c i alts le nal)
noVarShiftAboveLocal c i (UCaseLit e _ arms def) le (NVCaseLit ne na nd) =
    NVCaseLit (noVarShiftAboveLocal c i e le ne) (noVarShiftsAboveLocal (Succ c) (Succ i) arms (LESucc le) na) (noVarShiftAboveLocal (Succ c) (Succ i) def (LESucc le) nd)
noVarShiftAboveLocal c i (UCaseR s alts) le (NVCaseR ns nal) = NVCaseR (noVarShiftAboveLocal c i s le ns) (noVarShiftsAboveLocal c i alts le nal)
noVarShiftAboveLocal c i (UFam _ args) le (NVFam nas) = NVFam (noVarShiftsAboveLocal c i args le nas)
noVarShiftAboveLocal c i (UFix b) le (NVFix nb) = NVFix (noVarShiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarShiftAboveLocal c i (UPrimOp1 _ _ a) le (NVPrimOp1 na) = NVPrimOp1 (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UPrimOp2 _ _ a b) le (NVPrimOp2 na nb) = NVPrimOp2 (noVarShiftAboveLocal c i a le na) (noVarShiftAboveLocal c i b le nb)
noVarShiftAboveLocal c i (UUSum _ a) le (NVUSum na) = NVUSum (noVarShiftAboveLocal c i a le na)
noVarShiftAboveLocal c i (UCaseUSum s alts) le (NVCaseUSum ns nal) = NVCaseUSum (noVarShiftAboveLocal c i s le ns) (noVarShiftsAboveLocal c i alts le nal)

-- | List form of 'noVarShiftAboveLocal'.
noVarShiftsAboveLocal :: foreach (c :: Nat) (i :: Nat) (us :: List U) -> LE (Succ c) i -> NoVarUs c us -> NoVarUs c (shiftUs i us)
noVarShiftsAboveLocal _ _ [] _ NVNil = NVNil
noVarShiftsAboveLocal c i (u : us) le (NVCons nu nus) = NVCons (noVarShiftAboveLocal c i u le nu) (noVarShiftsAboveLocal c i us le nus)

-- | Lifted thinning preserves @NoVarU Zero (eraseTy b)@.
noVarZeroLiftThinLocal :: foreach (th :: Thin) (b :: Ty) -> NoVarU Zero (eraseTy b) -> NoVarU Zero (eraseTy (shiftTyThin (liftThin th) b))
noVarZeroLiftThinLocal [] _ nv = nv
noVarZeroLiftThinLocal (c : cs) b nv =
    case eraseShiftTy (Succ c) b of
        Refl -> noVarZeroLiftThinLocal cs (shiftTy (Succ c) b) (noVarShiftAboveLocal Zero (Succ c) (eraseTy b) (LESucc LEZero) nv)

-- | Unshift @Neq c (shiftVar i x)@ back to @Neq c x@ when @i > c@.
neqUnshiftAboveLocal :: foreach (c :: Nat) (i :: Nat) (x :: Nat) -> LE (Succ c) i -> Neq c (shiftVar i x) -> Neq c x
neqUnshiftAboveLocal Zero (Succ _) Zero _ (NeqGt lt) = case lt of {}
neqUnshiftAboveLocal Zero (Succ _) Zero _ (NeqLt lt) = case lt of {}
neqUnshiftAboveLocal Zero (Succ _) (Succ _) _ _ = NeqLt (LESucc LEZero)
neqUnshiftAboveLocal (Succ _) Zero _ le _ = case le of {}
neqUnshiftAboveLocal (Succ _) (Succ _) Zero _ _ = NeqGt (LESucc LEZero)
neqUnshiftAboveLocal (Succ c) (Succ i) (Succ x) (LESucc le) neq =
    case neqUnshiftAboveLocal c i x le (invNeqSucc neq) of
        NeqGt lt -> NeqGt (LESucc lt)
        NeqLt lt -> NeqLt (LESucc lt)

-- | Unshift @NoVarU c (shiftU i u)@ back to @NoVarU c u@ when @i > c@.
noVarUnshiftAboveLocal :: foreach (c :: Nat) (i :: Nat) (u :: U) -> LE (Succ c) i -> NoVarU c (shiftU i u) -> NoVarU c u
noVarUnshiftAboveLocal c i (UVar x) le (NVVar _ neq) = NVVar (Is x) (neqUnshiftAboveLocal c i x le neq)
noVarUnshiftAboveLocal _ _ (UVisibility _) _ NVVisibility = NVVisibility
noVarUnshiftAboveLocal _ _ (ULit _) _ NVLit = NVLit
noVarUnshiftAboveLocal c i (ULam b) le (NVLam nb) = NVLam (noVarUnshiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarUnshiftAboveLocal c i (UPack w e) le (NVPack nw ne) = NVPack (noVarUnshiftAboveLocal c i w le nw) (noVarUnshiftAboveLocal c i e le ne)
noVarUnshiftAboveLocal c i (UOpen p b) le (NVOpen np nb) = NVOpen (noVarUnshiftAboveLocal c i p le np) (noVarUnshiftAboveLocal (Succ (Succ c)) (Succ (Succ i)) b (LESucc (LESucc le)) nb)
noVarUnshiftAboveLocal c i (UIntAdd _ a b) le (NVIntAdd na nb) = NVIntAdd (noVarUnshiftAboveLocal c i a le na) (noVarUnshiftAboveLocal c i b le nb)
noVarUnshiftAboveLocal c i (UApp f a) le (NVApp nf na) = NVApp (noVarUnshiftAboveLocal c i f le nf) (noVarUnshiftAboveLocal c i a le na)
noVarUnshiftAboveLocal c i (UCon _ _ as) le (NVCon nas) = NVCon (noVarUnshiftsAboveLocal c i as le nas)
noVarUnshiftAboveLocal c i (UNode _ _ as) le (NVNode nas) = NVNode (noVarUnshiftsAboveLocal c i as le nas)
noVarUnshiftAboveLocal c i (UTyApp f a) le (NVTyApp nf na) = NVTyApp (noVarUnshiftAboveLocal c i f le nf) (noVarUnshiftAboveLocal c i a le na)
noVarUnshiftAboveLocal c i (UBind b) le (NVBind nb) = NVBind (noVarUnshiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarUnshiftAboveLocal c i (UNom u) le (NVNom nu) = NVNom (noVarUnshiftAboveLocal c i u le nu)
noVarUnshiftAboveLocal c i (UCase s alts) le (NVCase ns nal) = NVCase (noVarUnshiftAboveLocal c i s le ns) (noVarUnshiftsAboveLocal c i alts le nal)
noVarUnshiftAboveLocal c i (UCaseLit e _ arms def) le (NVCaseLit ne na nd) =
    NVCaseLit (noVarUnshiftAboveLocal c i e le ne) (noVarUnshiftsAboveLocal (Succ c) (Succ i) arms (LESucc le) na) (noVarUnshiftAboveLocal (Succ c) (Succ i) def (LESucc le) nd)
noVarUnshiftAboveLocal c i (UCaseR s alts) le (NVCaseR ns nal) = NVCaseR (noVarUnshiftAboveLocal c i s le ns) (noVarUnshiftsAboveLocal c i alts le nal)
noVarUnshiftAboveLocal c i (UFam _ args) le (NVFam nas) = NVFam (noVarUnshiftsAboveLocal c i args le nas)
noVarUnshiftAboveLocal c i (UFix b) le (NVFix nb) = NVFix (noVarUnshiftAboveLocal (Succ c) (Succ i) b (LESucc le) nb)
noVarUnshiftAboveLocal c i (UPrimOp1 _ _ a) le (NVPrimOp1 na) = NVPrimOp1 (noVarUnshiftAboveLocal c i a le na)
noVarUnshiftAboveLocal c i (UPrimOp2 _ _ a b) le (NVPrimOp2 na nb) = NVPrimOp2 (noVarUnshiftAboveLocal c i a le na) (noVarUnshiftAboveLocal c i b le nb)
noVarUnshiftAboveLocal c i (UUSum _ a) le (NVUSum na) = NVUSum (noVarUnshiftAboveLocal c i a le na)
noVarUnshiftAboveLocal c i (UCaseUSum s alts) le (NVCaseUSum ns nal) = NVCaseUSum (noVarUnshiftAboveLocal c i s le ns) (noVarUnshiftsAboveLocal c i alts le nal)

-- | List form of 'noVarUnshiftAboveLocal'.
noVarUnshiftsAboveLocal :: foreach (c :: Nat) (i :: Nat) (us :: List U) -> LE (Succ c) i -> NoVarUs c (shiftUs i us) -> NoVarUs c us
noVarUnshiftsAboveLocal _ _ [] _ NVNil = NVNil
noVarUnshiftsAboveLocal c i (u : us) le (NVCons nu nus) = NVCons (noVarUnshiftAboveLocal c i u le nu) (noVarUnshiftsAboveLocal c i us le nus)

-- | Unshift @NoVarU Zero (eraseTy (shiftTy (Succ c) body))@ back to @NoVarU Zero (eraseTy body)@.
noVarUnshiftAt :: foreach (c :: Nat) (body :: Ty) -> NoVarU Zero (eraseTy (shiftTy (Succ c) body)) -> NoVarU Zero (eraseTy body)
noVarUnshiftAt c body nv =
    case eraseShiftTy (Succ c) body of
        Refl -> noVarUnshiftAboveLocal Zero (Succ c) (eraseTy body) (LESucc LEZero) nv

-- | Iterate a single-step strengthening across any 'WorldWk' (non-mutual helper).
strWkFromOne ::
    foreach (sig :: Sig) (sh :: TyShape) ->
    ( foreach (c :: Nat) (a :: Ty) (b :: Ty) (w :: List Entry) (wm :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) ->
      FunExtWorld sig w ->
      InsertWorld sig c a b w wm ->
      SemRelAt sig sh wm (shiftTy c t) u1 u2 ->
      SemRelAt sig sh w t u1 u2
    ) ->
    foreach (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    SemRelAt sig sh w' (shiftTyThin th t) u1 u2 ->
    SemRelAt sig sh w t u1 u2
strWkFromOne _ _ _ _ _ [] _ _ _ _ WWId sr = sr
strWkFromOne sig sh strOne w w' (c : cs) t u1 u2 fw (WWStep _ a b wm iw rest) sr =
    let fwm = insertWorldTarget sig c a b w wm fw iw
        srM = strWkFromOne sig sh strOne wm w' cs (shiftTy c t) u1 u2 fwm rest sr
     in strOne c a b w wm t u1 u2 fw iw srM

-- | Bundled weakening and single-step strengthening for a fixed 'TyShape'.
type WkStrAt :: Sig -> TyShape -> Type
data WkStrAt sig sh where
    MkWkStrAt ::
        ( foreach (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
          FunExtWorld sig w ->
          WorldWk sig th w w' ->
          SemRelAt sig sh w t u1 u2 ->
          SemRelAt sig sh w' (shiftTyThin th t) u1 u2
        ) ->
        ( foreach (c :: Nat) (a :: Ty) (b :: Ty) (w :: List Entry) (wm :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) ->
          FunExtWorld sig w ->
          InsertWorld sig c a b w wm ->
          SemRelAt sig sh wm (shiftTy c t) u1 u2 ->
          SemRelAt sig sh w t u1 u2
        ) ->
        WkStrAt sig sh

-- | Single-argument structural recursion on 'TyShape' proving weakening and strengthening together.
wkStrAt :: foreach (sig :: Sig) (sh :: TyShape) -> WkStrAt sig sh
wkStrAt _ (ShCon d) =
    MkWkStrAt
        (\_ _ th (TCon _) _ _ _ _ (SRGround gs) -> case shiftConThinLocal th d of Refl -> SRGround gs)
        (\_ _ _ _ _ (TCon _) _ _ _ _ (SRGround gs) -> SRGround gs)
wkStrAt sig (ShApp shF shA) =
    MkWkStrAt
        ( \w w' th t u1 u2 fw ww sr ->
            case viewEqShape sig shF shA w t u1 u2 sr of
                IsEqShape d _ (SREq k0 nd ik eqK kl kr r1 r2 ie) ->
                    case t of
                        TApp (TApp (TApp (TCon _) kArg) l) r ->
                            let cc = worldCoerCtx fw
                                wk = worldWkToCoerWk ww
                                cl = coerCtxClosedKind sig w l cc kl
                                cr = coerCtxClosedKind sig w r cc kr
                             in case shiftEqSpineThin th d kArg l r of
                                    Refl -> case shiftKindThinTyLocal th kArg of
                                        Refl -> case idxKindTyShiftThin th ik of
                                            Refl -> case eraseShiftTyThinClosed th l cl of
                                                Refl -> case eraseShiftTyThinClosed th r cr of
                                                    Refl ->
                                                        SREq
                                                            k0
                                                            nd
                                                            ik
                                                            (tyEqWk sig w w' th k0 kArg cc wk eqK)
                                                            (coerWkKind sig w l wk kl)
                                                            (coerWkKind sig w r wk kr)
                                                            r1
                                                            r2
                                                            ie
        )
        ( \c a b w wm t u1 u2 fw iw sr ->
            case viewEqShape sig shF shA wm (shiftTy c t) u1 u2 sr of
                IsEqShape d _ (SREq k0 nd ik eqK kl kr r1 r2 ie) ->
                    case shiftTyEqSpineInv c d t Refl of
                        IsEqSpine kArg l r Refl ->
                            let cc = worldCoerCtx fw
                                wk1 = CWStep c a b wm (insertWorldToInsert iw) CWId
                                eqK0 = tyEqStrengthenIdxKindF sig c a b w wm k0 kArg fw wk1 ik (case idxKindTyShiftThin [c] ik of Refl -> eqK)
                                kl0 = strengthenOneKind sig c w wm l kArg wk1 kl
                                kr0 = strengthenOneKind sig c w wm r kArg wk1 kr
                                cl = coerCtxClosedKind sig w l cc kl0
                                cr = coerCtxClosedKind sig w r cc kr0
                             in case eraseShiftTyThinClosed [c] l cl of
                                    Refl -> case eraseShiftTyThinClosed [c] r cr of
                                        Refl -> SREq k0 nd ik eqK0 kl0 kr0 r1 r2 ie
        )
wkStrAt sig (ShArr tm _ _ shA shB) =
    case wkStrAt sig shA of
        MkWkStrAt wkA strA -> case wkStrAt sig shB of
            MkWkStrAt wkB strB ->
                MkWkStrAt
                    ( \w w' th (TArr _ mf mp h1 h2 a b) u1 u2 fw ww (SRArr l1 l2 appFn) ->
                        case shiftArrThinLocal th tm mf mp h1 h2 a b of
                            Refl ->
                                SRArr
                                    l1
                                    l2
                                    ( \w1 w2 (MkEnt ew1 ew2 r') ->
                                        let r = strWkFromOne sig shA strA w w' th a w1 w2 fw ww r'
                                            ent = MkEnt (entWitnessStrengthenWk a ww ew1) (entWitnessStrengthenWk a ww ew2) r
                                         in wkB w w' th b (UApp u1 w1) (UApp u2 w2) fw ww (appFn w1 w2 ent)
                                    )
                    )
                    ( \c a b w wm t u1 u2 fw iw (SRArr l1 l2 appFn) ->
                        case shiftTyArrInvLocal c t Refl of
                            IsArrLocal _ _ _ _ _ dom cod Refl ->
                                let ww1 = WWStep c a b wm iw WWId
                                 in SRArr
                                        l1
                                        l2
                                        ( \w1 w2 ent ->
                                            let ent' = entWk sig w wm [c] dom w1 w2 fw ww1 (wkA w wm [c] dom w1 w2 fw ww1) ent
                                             in strB c a b w wm cod (UApp u1 w1) (UApp u2 w2) fw iw (appFn w1 w2 ent')
                                        )
                    )
wkStrAt sig (ShPi tm _ _ _ shB) =
    case wkStrAt sig shB of
        MkWkStrAt wkB strB ->
            MkWkStrAt
                ( \w w' th (TPi _ vis mp (TCon d) b) u1 u2 fw ww (SRPi decl l1 l2 appFn) ->
                    case shiftPiThinLocal th tm vis mp (TCon d) b of
                        Refl -> case shiftConThinLocal th d of
                            Refl ->
                                SRPi
                                    decl
                                    l1
                                    l2
                                    ( \w1 w2 (MkEnt ew1 ew2 r') arg val p1 p2 ->
                                        let ent = MkEnt (entWitnessStrengthenWk (TCon d) ww (case shiftConThinLocal th d of Refl -> ew1)) (entWitnessStrengthenWk (TCon d) ww (case shiftConThinLocal th d of Refl -> ew2)) (case r' of SRGround gs -> SRGround gs)
                                         in case shiftGroundValThin th d val of
                                                Refl -> case shiftTyThinInstTm th b arg of
                                                    Refl -> wkB w w' th (instTm b arg) (UApp u1 w1) (UApp u2 w2) fw ww (appFn w1 w2 ent arg val p1 p2)
                                    )
                )
                ( \c a b w wm t u1 u2 fw iw (SRPi decl l1 l2 appFn) ->
                    case shiftTyPiInvLocal c t Refl of
                        IsPiLocal _ _ _ dom body Refl ->
                            case dom of
                                TCon d ->
                                    let ww1 = WWStep c a b wm iw WWId
                                     in SRPi
                                            decl
                                            l1
                                            l2
                                            ( \w1 w2 ent arg val p1 p2 ->
                                                let ent' = entWk sig w wm [c] (TCon d) w1 w2 fw ww1 (\(SRGround gs) -> SRGround gs) ent
                                                 in case shiftGroundValOne c d val of
                                                        Refl -> case shiftTyThinInstTm [c] body arg of
                                                            Refl -> strB c a b w wm (instTm body arg) (UApp u1 w1) (UApp u2 w2) fw iw (appFn w1 w2 ent' arg val p1 p2)
                                            )
                                _ -> case shiftTyConInvLocal c dom Refl of {}
                )
wkStrAt sig (ShCoArr _ _ shB) =
    case wkStrAt sig shB of
        MkWkStrAt _ strB ->
            MkWkStrAt
                ( \_ _ th (TCoArr k1 k2 l r b) _ _ _ ww (SRCoArr nv l1 l2 appFn) ->
                    case shiftCoArrThinLocal th k1 k2 l r b of
                        Refl ->
                            SRCoArr
                                (noVarZeroLiftThinLocal th b nv)
                                l1
                                l2
                                ( \ww2 lr2 c dc z cz ->
                                    case worldWkThin ww2 of
                                        Is th2 -> case shiftTyThinAppend th th2 l of
                                            Refl -> case shiftTyThinAppend th th2 r of
                                                Refl -> case liftThinAppendLocal th th2 of
                                                    Refl -> case shiftTyThinAppend (liftThin th) (liftThin th2) b of
                                                        Refl -> appFn (worldWkComp ww ww2) lr2 c dc z cz
                                )
                )
                ( \c a b w wm t u1 u2 fw iw (SRCoArr nv l1 l2 appFn) ->
                    case shiftTyCoArrInvLocal c t Refl of
                        IsCoArrLocal _ _ l r body Refl ->
                            SRCoArr
                                (noVarUnshiftAt c body nv)
                                l1
                                l2
                                ( \ww2 lr2 co dco z cz ->
                                    case worldWkThin ww2 of
                                        Is th2 -> case worldWkTargetCtx w ww2 of
                                            Is w2 -> case worldWkPushoutStep sig c a b th2 w wm w2 fw iw ww2 of
                                                MkWorldPushout w3 thM3 th23 wwM3 ww23 shEq ->
                                                    let fw2 = worldWkTarget sig w fw ww2
                                                        cc2 = worldCoerCtx fw2
                                                        wk23 = worldWkToCoerWk ww23
                                                        lr3 = tyEqWk sig w2 w3 th23 (shiftTyThin th2 l) (shiftTyThin th2 r) cc2 wk23 lr2
                                                        dco3 = coerWkCo sig w2 co wk23 dco
                                                     in case shiftTyThinAppend [c] thM3 l of
                                                            Refl -> case shiftTyThinAppend [c] thM3 r of
                                                                Refl -> case shiftTyThinAppend th2 th23 l of
                                                                    Refl -> case shiftTyThinAppend th2 th23 r of
                                                                        Refl -> case liftThinNZero (c : thM3) of
                                                                            Refl -> case liftThinNZero (appendThin th2 th23) of
                                                                                Refl -> case shEq Zero l of
                                                                                    Refl -> case shEq Zero r of
                                                                                        Refl -> case liftThinNOne (c : thM3) of
                                                                                            Refl -> case liftThinNOne (appendThin th2 th23) of
                                                                                                Refl -> case shEq (Succ Zero) body of
                                                                                                    Refl -> case liftThinAppendLocal [c] thM3 of
                                                                                                        Refl -> case liftThinAppendLocal th2 th23 of
                                                                                                            Refl -> case shiftTyThinAppend (liftThin [c]) (liftThin thM3) body of
                                                                                                                Refl -> case shiftTyThinAppend (liftThin th2) (liftThin th23) body of
                                                                                                                    Refl -> case shiftTyThinInstCo th23 (shiftTyThin (liftThin th2) body) co of
                                                                                                                        Refl ->
                                                                                                                            strWkFromOne
                                                                                                                                sig
                                                                                                                                shB
                                                                                                                                strB
                                                                                                                                w2
                                                                                                                                w3
                                                                                                                                th23
                                                                                                                                (instCo (shiftTyThin (liftThin th2) body) co)
                                                                                                                                (UApp u1 z)
                                                                                                                                (UApp u2 z)
                                                                                                                                fw2
                                                                                                                                ww23
                                                                                                                                (appFn wwM3 lr3 (shiftCoThin th23 co) dco3 z cz)
                                )
                )
wkStrAt _ ShLeaf = MkWkStrAt (\_ _ _ _ _ _ _ _ sr -> case sr of {}) (\_ _ _ _ _ _ _ _ _ _ sr -> case sr of {})
wkStrAt _ ShMatchTy = MkWkStrAt (\_ _ _ _ _ _ _ _ sr -> case sr of {}) (\_ _ _ _ _ _ _ _ _ _ sr -> case sr of {})
wkStrAt _ ShMultTy = MkWkStrAt (\_ _ _ _ _ _ _ _ sr -> case sr of {}) (\_ _ _ _ _ _ _ _ _ _ sr -> case sr of {})
wkStrAt _ ShOther = MkWkStrAt (\_ _ _ _ _ _ _ _ sr -> case sr of {}) (\_ _ _ _ _ _ _ _ _ _ sr -> case sr of {})

-- | Helper: inversion of @shiftTy c t = TCon d@.
shiftTyConInvLocal :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TCon d -> t :~: TCon d
shiftTyConInvLocal _ (TCon _) Refl = Refl
shiftTyConInvLocal _ (TTm _) eq = case eq of {}
shiftTyConInvLocal _ (TPro _ _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TVar _) eq = case eq of {}
shiftTyConInvLocal _ TMultOne eq = case eq of {}
shiftTyConInvLocal _ TMultMany eq = case eq of {}
shiftTyConInvLocal _ (TMultMul _ _) eq = case eq of {}
shiftTyConInvLocal _ TMatchability eq = case eq of {}
shiftTyConInvLocal _ TMultiplicity eq = case eq of {}
shiftTyConInvLocal _ (TApp _ _) eq = case eq of {}
shiftTyConInvLocal _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TSolo _) eq = case eq of {}
shiftTyConInvLocal _ (TPrim _) eq = case eq of {}
shiftTyConInvLocal _ (TAll _ _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TExists _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TCApp _ _) eq = case eq of {}
shiftTyConInvLocal _ (TCast _ _) eq = case eq of {}
shiftTyConInvLocal _ (THidden _) eq = case eq of {}
shiftTyConInvLocal _ (TFam _ _) eq = case eq of {}
shiftTyConInvLocal _ TSize eq = case eq of {}
shiftTyConInvLocal _ TExtSize eq = case eq of {}
shiftTyConInvLocal _ TSize0 eq = case eq of {}
shiftTyConInvLocal _ (TSizeUp _) eq = case eq of {}
shiftTyConInvLocal _ (TSizeMax _ _) eq = case eq of {}
shiftTyConInvLocal _ (TSizeFin _) eq = case eq of {}
shiftTyConInvLocal _ TSizeInfty eq = case eq of {}
shiftTyConInvLocal _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TSizeSub _ _) eq = case eq of {}
shiftTyConInvLocal _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyConInvLocal _ (TSizeArr _ _) eq = case eq of {}
shiftTyConInvLocal _ TSort eq = case eq of {}
shiftTyConInvLocal _ (TTypeHead _ _) eq = case eq of {}
shiftTyConInvLocal _ TLevity eq = case eq of {}
shiftTyConInvLocal _ (TLevVal _) eq = case eq of {}
shiftTyConInvLocal _ TRuntimeRep eq = case eq of {}
shiftTyConInvLocal _ (TRepBoxed _) eq = case eq of {}
shiftTyConInvLocal _ (TRepScalar _) eq = case eq of {}
shiftTyConInvLocal _ (TRepTuple _) eq = case eq of {}
shiftTyConInvLocal _ (TRepSum _) eq = case eq of {}
shiftTyConInvLocal _ (TStatePrim _) eq = case eq of {}
shiftTyConInvLocal _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyConInvLocal _ (TUnboxedSum _ _) eq = case eq of {}

-- | Helper: inversion of @shiftTy c t = TApp f a@.
type IsAppLocal :: Nat -> Ty -> Ty -> Ty -> Type
data IsAppLocal c t f a where
    IsAppLocal ::
        forall c t.
        foreach (f0 :: Ty) (a0 :: Ty) ->
        t :~: TApp f0 a0 ->
        IsAppLocal c t (shiftTy c f0) (shiftTy c a0)

-- | If @shiftTy c t@ is a 'TApp', then @t@ is a 'TApp'.
shiftTyAppInvLocal :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TApp f a -> IsAppLocal c t f a
shiftTyAppInvLocal _ (TApp f0 a0) Refl = IsAppLocal f0 a0 Refl
shiftTyAppInvLocal _ (TTm _) eq = case eq of {}
shiftTyAppInvLocal _ (TPro _ _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TVar _) eq = case eq of {}
shiftTyAppInvLocal _ TMultOne eq = case eq of {}
shiftTyAppInvLocal _ TMultMany eq = case eq of {}
shiftTyAppInvLocal _ (TMultMul _ _) eq = case eq of {}
shiftTyAppInvLocal _ TMatchability eq = case eq of {}
shiftTyAppInvLocal _ TMultiplicity eq = case eq of {}
shiftTyAppInvLocal _ (TCon _) eq = case eq of {}
shiftTyAppInvLocal _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TSolo _) eq = case eq of {}
shiftTyAppInvLocal _ (TPrim _) eq = case eq of {}
shiftTyAppInvLocal _ (TAll _ _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TExists _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TCApp _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TCast _ _) eq = case eq of {}
shiftTyAppInvLocal _ (THidden _) eq = case eq of {}
shiftTyAppInvLocal _ (TFam _ _) eq = case eq of {}
shiftTyAppInvLocal _ TSize eq = case eq of {}
shiftTyAppInvLocal _ TExtSize eq = case eq of {}
shiftTyAppInvLocal _ TSize0 eq = case eq of {}
shiftTyAppInvLocal _ (TSizeUp _) eq = case eq of {}
shiftTyAppInvLocal _ (TSizeMax _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TSizeFin _) eq = case eq of {}
shiftTyAppInvLocal _ TSizeInfty eq = case eq of {}
shiftTyAppInvLocal _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TSizeSub _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TSizeArr _ _) eq = case eq of {}
shiftTyAppInvLocal _ TSort eq = case eq of {}
shiftTyAppInvLocal _ (TTypeHead _ _) eq = case eq of {}
shiftTyAppInvLocal _ TLevity eq = case eq of {}
shiftTyAppInvLocal _ (TLevVal _) eq = case eq of {}
shiftTyAppInvLocal _ TRuntimeRep eq = case eq of {}
shiftTyAppInvLocal _ (TRepBoxed _) eq = case eq of {}
shiftTyAppInvLocal _ (TRepScalar _) eq = case eq of {}
shiftTyAppInvLocal _ (TRepTuple _) eq = case eq of {}
shiftTyAppInvLocal _ (TRepSum _) eq = case eq of {}
shiftTyAppInvLocal _ (TStatePrim _) eq = case eq of {}
shiftTyAppInvLocal _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyAppInvLocal _ (TUnboxedSum _ _) eq = case eq of {}

-- | Helper: inversion of @shiftTy c t = tConApp d [kArg, l, r]@.
type IsEqSpine :: Nat -> Nat -> Ty -> Ty -> Ty -> Ty -> Type
data IsEqSpine c d t kArg l r where
    IsEqSpine ::
        forall c d t.
        foreach (k0 :: Ty) (l0 :: Ty) (r0 :: Ty) ->
        t :~: tConApp d [k0, l0, r0] ->
        IsEqSpine c d t (shiftTy c k0) (shiftTy c l0) (shiftTy c r0)

-- | If @shiftTy c t@ is a 3-argument equality spine, then @t@ is also a 3-argument equality spine.
shiftTyEqSpineInv :: foreach (c :: Nat) (d :: Nat) (t :: Ty) -> shiftTy c t :~: tConApp d [kArg, l, r] -> IsEqSpine c d t kArg l r
shiftTyEqSpineInv c d t eq =
    case shiftTyAppInvLocal c t eq of
        IsAppLocal f1 r0 Refl -> case shiftTyAppInvLocal c f1 Refl of
            IsAppLocal f2 l0 Refl -> case shiftTyAppInvLocal c f2 Refl of
                IsAppLocal f3 k0 Refl -> case shiftTyConInvLocal c f3 Refl of
                    Refl -> IsEqSpine k0 l0 r0 Refl

-- | Helper: inversion of @shiftTy c t = TPi tm vis mp a b@.
type IsPiLocal :: Nat -> Ty -> TermMode -> RetVis -> Ty -> Ty -> Ty -> Type
data IsPiLocal c t tm vis mp a b where
    IsPiLocal ::
        forall c t.
        foreach (tm0 :: TermMode) (v0 :: RetVis) (mp0 :: Ty) (a0 :: Ty) (b0 :: Ty) ->
        t :~: TPi tm0 v0 mp0 a0 b0 ->
        IsPiLocal c t tm0 v0 (shiftTy c mp0) (shiftTy c a0) (shiftTy (Succ c) b0)

-- | If @shiftTy c t@ is a 'TPi', then @t@ is a 'TPi'.
shiftTyPiInvLocal :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TPi tm vis mp a b -> IsPiLocal c t tm vis mp a b
shiftTyPiInvLocal _ (TPi tm0 v0 mp0 a0 b0) Refl = IsPiLocal tm0 v0 mp0 a0 b0 Refl
shiftTyPiInvLocal _ (TTm _) eq = case eq of {}
shiftTyPiInvLocal _ (TPro _ _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TVar _) eq = case eq of {}
shiftTyPiInvLocal _ TMultOne eq = case eq of {}
shiftTyPiInvLocal _ TMultMany eq = case eq of {}
shiftTyPiInvLocal _ (TMultMul _ _) eq = case eq of {}
shiftTyPiInvLocal _ TMatchability eq = case eq of {}
shiftTyPiInvLocal _ TMultiplicity eq = case eq of {}
shiftTyPiInvLocal _ (TCon _) eq = case eq of {}
shiftTyPiInvLocal _ (TApp _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TCoArr _ _ _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TSolo _) eq = case eq of {}
shiftTyPiInvLocal _ (TPrim _) eq = case eq of {}
shiftTyPiInvLocal _ (TAll _ _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TExists _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TCApp _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TCast _ _) eq = case eq of {}
shiftTyPiInvLocal _ (THidden _) eq = case eq of {}
shiftTyPiInvLocal _ (TFam _ _) eq = case eq of {}
shiftTyPiInvLocal _ TSize eq = case eq of {}
shiftTyPiInvLocal _ TExtSize eq = case eq of {}
shiftTyPiInvLocal _ TSize0 eq = case eq of {}
shiftTyPiInvLocal _ (TSizeUp _) eq = case eq of {}
shiftTyPiInvLocal _ (TSizeMax _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TSizeFin _) eq = case eq of {}
shiftTyPiInvLocal _ TSizeInfty eq = case eq of {}
shiftTyPiInvLocal _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TSizeSub _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TSizeArr _ _) eq = case eq of {}
shiftTyPiInvLocal _ TSort eq = case eq of {}
shiftTyPiInvLocal _ (TTypeHead _ _) eq = case eq of {}
shiftTyPiInvLocal _ TLevity eq = case eq of {}
shiftTyPiInvLocal _ (TLevVal _) eq = case eq of {}
shiftTyPiInvLocal _ TRuntimeRep eq = case eq of {}
shiftTyPiInvLocal _ (TRepBoxed _) eq = case eq of {}
shiftTyPiInvLocal _ (TRepScalar _) eq = case eq of {}
shiftTyPiInvLocal _ (TRepTuple _) eq = case eq of {}
shiftTyPiInvLocal _ (TRepSum _) eq = case eq of {}
shiftTyPiInvLocal _ (TStatePrim _) eq = case eq of {}
shiftTyPiInvLocal _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyPiInvLocal _ (TUnboxedSum _ _) eq = case eq of {}

-- | Helper: inversion of @shiftTy c t = TCoArr k1 k2 l r b@.
type IsCoArrLocal :: Nat -> Ty -> Kind -> Kind -> Ty -> Ty -> Ty -> Type
data IsCoArrLocal c t k1 k2 l r b where
    IsCoArrLocal ::
        forall c t.
        foreach (k10 :: Kind) (k20 :: Kind) (l0 :: Ty) (r0 :: Ty) (b0 :: Ty) ->
        t :~: TCoArr k10 k20 l0 r0 b0 ->
        IsCoArrLocal c t (shiftKind c k10) (shiftKind c k20) (shiftTy c l0) (shiftTy c r0) (shiftTy (Succ c) b0)

-- | If @shiftTy c t@ is a 'TCoArr', then @t@ is a 'TCoArr'.
shiftTyCoArrInvLocal :: foreach (c :: Nat) (t :: Ty) -> shiftTy c t :~: TCoArr k1 k2 l r b -> IsCoArrLocal c t k1 k2 l r b
shiftTyCoArrInvLocal _ (TCoArr k10 k20 l0 r0 b0) Refl = IsCoArrLocal k10 k20 l0 r0 b0 Refl
shiftTyCoArrInvLocal _ (TTm _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TPro _ _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TVar _) eq = case eq of {}
shiftTyCoArrInvLocal _ TMultOne eq = case eq of {}
shiftTyCoArrInvLocal _ TMultMany eq = case eq of {}
shiftTyCoArrInvLocal _ (TMultMul _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ TMatchability eq = case eq of {}
shiftTyCoArrInvLocal _ TMultiplicity eq = case eq of {}
shiftTyCoArrInvLocal _ (TCon _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TApp _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TArr _ _ _ _ _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TPi _ _ _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TSolo _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TPrim _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TAll _ _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TExists _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TCoArrR _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TCApp _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TCast _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (THidden _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TFam _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ TSize eq = case eq of {}
shiftTyCoArrInvLocal _ TExtSize eq = case eq of {}
shiftTyCoArrInvLocal _ TSize0 eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeUp _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeMax _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeFin _) eq = case eq of {}
shiftTyCoArrInvLocal _ TSizeInfty eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeLt _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeLe _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeSub _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TDelayed _ _ _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TSizeArr _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ TSort eq = case eq of {}
shiftTyCoArrInvLocal _ (TTypeHead _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ TLevity eq = case eq of {}
shiftTyCoArrInvLocal _ (TLevVal _) eq = case eq of {}
shiftTyCoArrInvLocal _ TRuntimeRep eq = case eq of {}
shiftTyCoArrInvLocal _ (TRepBoxed _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TRepScalar _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TRepTuple _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TRepSum _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TStatePrim _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TUnboxedTuple _ _) eq = case eq of {}
shiftTyCoArrInvLocal _ (TUnboxedSum _ _) eq = case eq of {}

-- | Lemma 7 (weakening) on 'SemRelAt' across an arbitrary 'WorldWk'.
semRelWkAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    SemRelAt sig sh w t u1 u2 ->
    SemRelAt sig sh w' (shiftTyThin th t) u1 u2
semRelWkAt sig sh w w' th t u1 u2 fw ww sr =
    case wkStrAt sig sh of
        MkWkStrAt wk _ -> wk w w' th t u1 u2 fw ww sr

-- | Lemma 7 (single-step strengthening) on 'SemRelAt'.
semRelStrengthenOneAt ::
    foreach (sig :: Sig) (sh :: TyShape) (c :: Nat) (a :: Ty) (b :: Ty) (w :: List Entry) (wm :: List Entry) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    InsertWorld sig c a b w wm ->
    SemRelAt sig sh wm (shiftTy c t) u1 u2 ->
    SemRelAt sig sh w t u1 u2
semRelStrengthenOneAt sig sh c a b w wm t u1 u2 fw iw sr =
    case wkStrAt sig sh of
        MkWkStrAt _ str -> str c a b w wm t u1 u2 fw iw sr

-- | Lemma 7 (multi-step strengthening) on 'SemRelAt'.
semRelStrengthenWkAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    SemRelAt sig sh w' (shiftTyThin th t) u1 u2 ->
    SemRelAt sig sh w t u1 u2
semRelStrengthenWkAt sig sh w w' th t u1 u2 fw ww sr =
    case wkStrAt sig sh of
        MkWkStrAt _ str -> strWkFromOne sig sh str w w' th t u1 u2 fw ww sr

-- | Lemma 7 (weakening) on 'SemRel'.
semRelWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    SemRel sig w t u1 u2 ->
    SemRel sig w' (shiftTyThin th t) u1 u2
semRelWk sig w w' th t u1 u2 fw ww (MkSemRel sh eqSh sr) =
    case tyShapeShiftThin th t of
        Refl -> MkSemRel sh eqSh (semRelWkAt sig sh w w' th t u1 u2 fw ww sr)

-- | Lemma 7 (top strengthening) on 'SemRelAt'.
semRelStrengthenTopAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (a :: Ty) (b :: Ty) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WfEntry sig w (ECoer a b) ->
    TyEq sig w a b ->
    SemRelAt sig sh (ECoer a b : w) (shiftTy Zero t) u1 u2 ->
    SemRelAt sig sh w t u1 u2
semRelStrengthenTopAt sig sh w a b t u1 u2 fw we eq sr =
    semRelStrengthenOneAt sig sh Zero a b w (ECoer a b : w) t u1 u2 fw (IWZ we eq) sr

-- | Lemma 7 (top strengthening) on 'SemRel'.
semRelStrengthenTop ::
    foreach (sig :: Sig) (w :: List Entry) (a :: Ty) (b :: Ty) (t :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    WfEntry sig w (ECoer a b) ->
    TyEq sig w a b ->
    SemRel sig (ECoer a b : w) (shiftTy Zero t) u1 u2 ->
    SemRel sig w t u1 u2
semRelStrengthenTop sig w a b t u1 u2 fw we eq (MkSemRel sh eqSh sr) =
    case tyShapeShift Zero t of
        Refl -> MkSemRel sh eqSh (semRelStrengthenTopAt sig sh w a b t u1 u2 fw we eq sr)

--------------------------------------------------------------------------------
-- Part 9: Lemmas 4 and 4' (Index invariance / Cast-Inv and coercion instance)
--------------------------------------------------------------------------------

-- | Pair of endpoint kindings extracted from a 3-argument equality spine @tConApp d [kArg, l, r] : Type@.
type EqSpineKinds :: Sig -> List Entry -> Ty -> Ty -> Ty -> Type
data EqSpineKinds sig w kArg l r where
    MkEqSpineKinds ::
        HasKind sig w kArg KType ->
        HasKind sig w l (KVal kArg) ->
        HasKind sig w r (KVal kArg) ->
        EqSpineKinds sig w kArg l r

-- | Helper: thinning distributes into 'KVal'.
shiftKindThinTyLocal :: foreach (th :: Thin) (t :: Ty) -> shiftKindThin th (KVal t) :~: KVal (shiftTyThin th t)
shiftKindThinTyLocal [] _ = Refl
shiftKindThinTyLocal (c : cs) t = shiftKindThinTyLocal cs (shiftTy c t)

-- | Helper: thinning preserves 'KType'.
shiftKindThinTypeLocal :: foreach (th :: Thin) -> shiftKindThin th KType :~: KType
shiftKindThinTypeLocal [] = Refl
shiftKindThinTypeLocal (_ : cs) = shiftKindThinTypeLocal cs

-- | Invert @HasKind w (tConApp d [kArg, l, r]) (KTy KClassSort h)@ for a nominal equality datatype.
kApp3EqInv ::
    foreach (kArg :: Ty) (l :: Ty) ->
    NominalEqDecl sig d ->
    HasKind sig w (tConApp d [kArg, l, r]) (KTy KClassSort h) ->
    EqSpineKinds sig w kArg l r
kApp3EqInv kArg l (MkNominalEqDecl _ lk) (KApp (KApp (KApp (KCon lk') hkArg _) hl _) hr _) =
    case lookupUnique lk lk' of
        Refl ->
            case kindedCanon kArg hkArg of
                Refl -> case substShiftTy Zero (typeRepl l) kArg of
                    Refl -> MkEqSpineKinds hkArg hl hr

-- | Two 'IdxKindF' types that are 'TyEq'-related are syntactically equal.
idxKindFTyEqRefl :: IdxKindF sig (KVal k1) -> IdxKindF sig (KVal k2) -> TyEq sig w k1 k2 -> k1 :~: k2
idxKindFTyEqRefl (IKFData _) (IKFData _) (MkTyEq _ Refl eq2 TEqExact) = case eq2 of Refl -> Refl
idxKindFTyEqRefl IKFMatch IKFMatch (MkTyEq _ Refl eq2 TEqExact) = case eq2 of Refl -> Refl
idxKindFTyEqRefl IKFMult IKFMult (MkTyEq _ Refl eq2 TEqExact) = case eq2 of Refl -> Refl
idxKindFTyEqRefl (IKFFun _ _) (IKFFun _ _) (MkTyEq _ Refl eq2 (TEqArr _ _ TEqExact TEqExact)) =
    case eq2 of Refl -> Refl
idxKindFTyEqRefl (IKFData _) (IKFFun _ _) (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl (IKFData _) IKFMatch (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl (IKFData _) IKFMult (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl (IKFFun _ _) (IKFData _) (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl (IKFFun _ _) IKFMatch (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl (IKFFun _ _) IKFMult (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl IKFMatch (IKFData _) (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl IKFMatch (IKFFun _ _) (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl IKFMatch IKFMult (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl IKFMult (IKFData _) (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl IKFMult (IKFFun _ _) (MkTyEq _ Refl eq2 _) = case eq2 of {}
idxKindFTyEqRefl IKFMult IKFMatch (MkTyEq _ Refl eq2 _) = case eq2 of {}

-- | Extract @IdxEq (KVal k0)@ from 'LeafRel' when the left leaf has kind @KVal kArg@ with @TyEq k0 kArg@.
leafToIdxEqModTyEq ::
    foreach (sig :: Sig) (t1 :: Ty) (t2 :: Ty) ->
    IdxKindF sig (KVal k0) ->
    TyEq sig w k0 kArg ->
    HasKind sig w t1 (KVal kArg) ->
    LeafRel sig w t1 t2 ->
    IdxEq sig (KVal k0) (eraseTy t1) (eraseTy t2)
leafToIdxEqModTyEq sig t1 t2 ik _ _ (LeafJoin _ j) = idxEqOfJoin sig (eraseTy t1) (eraseTy t2) ik j
leafToIdxEqModTyEq _ _ _ ik eqK h1 (LeafIdx _ ik' h1' _ _ ie) =
    case kindUnique h1 h1' of
        Refl -> case idxKindFTyEqRefl ik ik' eqK of
            Refl -> ie

-- | Lemma 4 (index invariance / Cast-Inv) on 'SemRelAt'.
semRelIndexInvAt ::
    foreach (sig :: Sig) (sh :: TyShape) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    tyShape t1 :~: sh ->
    tyShape t2 :~: sh ->
    TyEqAt sig sh w t1 t2 ->
    HasKind sig w t1 (KTy KClassSort h) ->
    HasKind sig w t2 (KTy KClassSort h) ->
    SemRelAt sig sh w t1 u1 u2 ->
    SemRelAt sig sh w t2 u1 u2
semRelIndexInvAt _ (ShCon _) _ _ _ _ _ _ _ _ TEqExact _ _ sr = sr
semRelIndexInvAt sig (ShApp shF shA) w t1 t2 u1 u2 fw s1 s2 eq _ hk2 sr =
    case viewEqShape sig shF shA w t1 u1 u2 sr of
        IsEqShape _ shK (SREq k0 nd ik eqK kl1 kr1 p1 p2 ie) ->
            case t1 of
                TApp (TApp (TApp (TCon _) kArg1) l1) rhs1 ->
                    case eq of
                        TEqApp (TEqApp (TEqApp TEqExact eqKArg) (TEqLeaf _ _ lrL)) (TEqLeaf _ _ lrR) ->
                            case t2 of
                                TApp (TApp (TApp (TCon _) kArg2) l2) rhs2 ->
                                    case s1 of
                                        Refl -> case s2 of
                                            Refl ->
                                                let cc = worldCoerCtx fw
                                                    eqK12 = MkTyEq @sig shK Refl Refl eqKArg
                                                    eqK2 = tyEqTrans sig w k0 kArg1 kArg2 cc eqK eqK12
                                                    ieL = leafToIdxEqModTyEq sig l1 l2 ik eqK kl1 lrL
                                                    ieR = leafToIdxEqModTyEq sig rhs1 rhs2 ik eqK kr1 lrR
                                                    ie2 = idxEqTrans sig (eraseTy l1) (idxEqSym ieL) (idxEqTrans sig (eraseTy rhs1) ie ieR)
                                                 in case kApp3EqInv kArg2 l2 nd hk2 of
                                                        MkEqSpineKinds _ kl2 kr2 -> SREq k0 nd ik eqK2 kl2 kr2 p1 p2 ie2
semRelIndexInvAt sig (ShArr _ _ _ shA shB) w (TArr _ _ _ _ _ a1 b1) (TArr _ _ _ _ _ a2 b2) u1 u2 fw s1 s2 (TEqArr _ _ eqA eqB) (KArr _ _ _ _ ha1 hb1) (KArr _ _ _ _ ha2 hb2) (SRArr l1 l2 appFn) =
    let cc = worldCoerCtx fw
        sa1 = case s1 of Refl -> Refl
        sa2 = case s2 of Refl -> Refl
        sb1 = case s1 of Refl -> Refl
        sb2 = case s2 of Refl -> Refl
        eqA21 = tyEqSymAt sig shA w a1 a2 cc eqA
        eqTyA21 = MkTyEq shA sa2 sa1 eqA21
     in SRArr
            l1
            l2
            ( \w1 w2 ent2 ->
                let ent1 = entCastTyEq sig w a2 a1 fw eqTyA21 (semRelIndexInvAt sig shA w a2 a1 w1 w2 fw sa2 sa1 eqA21 ha2 ha1) ent2
                 in semRelIndexInvAt sig shB w b1 b2 (UApp u1 w1) (UApp u2 w2) fw sb1 sb2 eqB hb1 hb2 (appFn w1 w2 ent1)
            )
semRelIndexInvAt sig (ShPi ModeL _ _ _ shB) w (TPi ModeL _ _ (TCon d) b1) (TPi ModeL _ _ _ b2) u1 u2 fw s1 s2 eq hk1 hk2 sr@(SRPi decl1 l1 l2 appFn) =
    case eq of
        TEqPiLRefl _ -> sr
        TEqPiL _ _ _ decl2 _ bodyFn ->
            case groundDeclUnique decl1 decl2 of
                Refl -> case (hk1, hk2) of
                    (KPi _ _ _ hb1, KPi _ _ _ hb2) ->
                        SRPi
                            decl1
                            l1
                            l2
                            ( \w1 w2 ent arg val p1 p2 ->
                                let dArg = toIrrel (groundValueInWorld sig w d arg fw decl1 val)
                                    hInst1 = kindSubst sig Zero (ERet (TCon d) : w) w (RANom (CoRefl unitBody)) arg b1 (SZ (Is (ERet (TCon d))) (HitRet (Is arg) dArg)) hb1
                                    hInst2 = kindSubst sig Zero (ERet (TCon d) : w) w (RANom (CoRefl unitBody)) arg b2 (SZ (Is (ERet (TCon d))) (HitRet (Is arg) dArg)) hb2
                                    sb1 = case tyShapeInstTmGround b1 arg val of Refl -> case s1 of Refl -> Refl
                                    sb2 = case tyShapeInstTmGround b2 arg val of Refl -> case s2 of Refl -> Refl
                                 in semRelIndexInvAt sig shB w (instTm b1 arg) (instTm b2 arg) (UApp u1 w1) (UApp u2 w2) fw sb1 sb2 (bodyFn arg val) hInst1 hInst2 (appFn w1 w2 ent arg val p1 p2)
                            )
semRelIndexInvAt sig (ShPi ModeP _ _ _ shB) w (TPi ModeP _ _ (TCon d) b1) (TPi ModeP _ _ _ b2) u1 u2 fw s1 s2 eq hk1 hk2 sr@(SRPi decl1 l1 l2 appFn) =
    case eq of
        TEqPiPRefl _ -> sr
        TEqPiP _ _ _ decl2 _ bodyFn ->
            case groundDeclUnique decl1 decl2 of
                Refl -> case (hk1, hk2) of
                    (KPi _ _ _ hb1, KPi _ _ _ hb2) ->
                        SRPi
                            decl1
                            l1
                            l2
                            ( \w1 w2 ent arg val p1 p2 ->
                                let dArg = toIrrel (groundValueInWorld sig w d arg fw decl1 val)
                                    hInst1 = kindSubst sig Zero (ERet (TCon d) : w) w (RANom (CoRefl unitBody)) arg b1 (SZ (Is (ERet (TCon d))) (HitRet (Is arg) dArg)) hb1
                                    hInst2 = kindSubst sig Zero (ERet (TCon d) : w) w (RANom (CoRefl unitBody)) arg b2 (SZ (Is (ERet (TCon d))) (HitRet (Is arg) dArg)) hb2
                                    sb1 = case tyShapeInstTmGround b1 arg val of Refl -> case s1 of Refl -> Refl
                                    sb2 = case tyShapeInstTmGround b2 arg val of Refl -> case s2 of Refl -> Refl
                                 in semRelIndexInvAt sig shB w (instTm b1 arg) (instTm b2 arg) (UApp u1 w1) (UApp u2 w2) fw sb1 sb2 (bodyFn CWId arg dArg) hInst1 hInst2 (appFn w1 w2 ent arg val p1 p2)
                            )
semRelIndexInvAt sig (ShCoArr sh1 sh2 shB) w (TCoArr _ _ l1 r1 b1) (TCoArr _ _ l2 r2 b2) u1 u2 fw s1 s2 eq (KCoArr _ _ hl1 hr1 hb1) (KCoArr _ _ _ _ hb2) sr@(SRCoArr nv1 l1Lam l2Lam appFn) =
    case eq of
        TEqCoArrRefl -> sr
        TEqCoArr _ nv2 el er bodyFn ->
            SRCoArr
                nv2
                l1Lam
                l2Lam
                ( \ww lr2 c2 dc2 z cz ->
                    case worldWkThin ww of
                        Is th -> case worldWkTargetCtx w ww of
                            Is w' ->
                                case (s1, s2, tyShapeShiftThin th l1, tyShapeShiftThin th r1, tyShapeShiftThin th l2, tyShapeShiftThin th r2) of
                                    (Refl, Refl, Refl, Refl, Refl, Refl) ->
                                        case lr2 of
                                            MkTyEq _ Refl Refl lr2At ->
                                                let fw' = worldWkTarget sig w fw ww
                                                    cc = worldCoerCtx fw
                                                    cc' = worldCoerCtx fw'
                                                    wk = worldWkToCoerWk ww
                                                    l1' = shiftTyThin th l1
                                                    r1' = shiftTyThin th r1
                                                    l2' = shiftTyThin th l2
                                                    r2' = shiftTyThin th r2
                                                    b1' = shiftTyThin (liftThin th) b1
                                                    b2' = shiftTyThin (liftThin th) b2
                                                    el' = tyEqWkAt sig sh1 w w' th l1 l2 cc wk el
                                                    er' = tyEqWkAt sig sh1 w w' th r1 r2 cc wk er
                                                    lr1At = tyEqTransAt sig sh1 w' l1' l2' r1' cc' el' (tyEqTransAt sig sh1 w' l2' r2' r1' cc' lr2At (tyEqSymAt sig sh1 w' r1' r2' cc' er'))
                                                    lr1 = MkTyEq sh1 Refl Refl lr1At
                                                    we1' = NomEntry (coerWkKind sig w l1 wk hl1) (coerWkKind sig w r1 wk hr1)
                                                    wwTop = worldWkTop l1' r1' w' we1' lr1
                                                    ww'' = worldWkComp ww wwTop
                                                    w'' = ECoer l1' r1' : w'
                                                    fw'' = WCons fw' we1' lr1
                                                    wkTop = coerWkTop l1' r1' w'
                                                    lr1TopAt = tyEqWkAt sig sh1 w' w'' [Zero] l1' r1' cc' wkTop lr1At
                                                    lr1Top = MkTyEq @sig sh1 (tyShapeShift Zero l1') (tyShapeShift Zero r1') lr1TopAt
                                                    dCVar0 = CVar EHere
                                                    dc2Top = coerWkCo sig w' c2 wkTop dc2
                                                 in case shiftEntryCoerThin th l1 r1 of
                                                        Refl -> case shiftEntryCoerThin th l2 r2 of
                                                            Refl -> case shiftKindThinTypeLocal (liftThin th) of
                                                                Refl -> case shiftTyThinAppend th [Zero] l1 of
                                                                    Refl -> case shiftTyThinAppend th [Zero] r1 of
                                                                        Refl -> case shiftTyThinAppend th [Zero] l2 of
                                                                            Refl -> case shiftTyThinAppend th [Zero] r2 of
                                                                                Refl -> case liftThinAppendLocal th [Zero] of
                                                                                    Refl -> case shiftTyThinAppend (liftThin th) [Succ Zero] b1 of
                                                                                        Refl -> case shiftTyThinAppend (liftThin th) [Succ Zero] b2 of
                                                                                            Refl ->
                                                                                                let hb1' = coerWkKind sig (ECoer l1 r1 : w) b1 (coerWkLift (ECoer l1 r1) wk) hb1
                                                                                                    hb2' = coerWkKind sig (ECoer l2 r2 : w) b2 (coerWkLift (ECoer l2 r2) wk) hb2
                                                                                                    hb1'' = coerWkKind sig (ECoer l1' r1' : w') b1' (coerWkLift (ECoer l1' r1') wkTop) hb1'
                                                                                                    hb2'' = coerWkKind sig (ECoer l2' r2' : w') b2' (coerWkLift (ECoer l2' r2') wkTop) hb2'
                                                                                                    sr1'' = appFn ww'' lr1Top (CoVar Zero) dCVar0 z cz
                                                                                                    eqB'' = bodyFn Refl (worldWkToCoerWk ww'') lr1TopAt (CoVar Zero) (shiftCo Zero c2) dCVar0 dc2Top
                                                                                                    hbInst1 = kindSubst sig Zero (ECoer (shiftTy Zero l1') (shiftTy Zero r1') : w'') w'' (RANom (CoVar Zero)) (ETy unitBody) (shiftTy (Succ Zero) b1') (SZ (Is (ECoer (shiftTy Zero l1') (shiftTy Zero r1'))) (HitCoer (Is (CoVar Zero)) dCVar0)) hb1''
                                                                                                    hbInst2 = kindSubst sig Zero (ECoer (shiftTy Zero l2') (shiftTy Zero r2') : w'') w'' (RANom (shiftCo Zero c2)) (ETy unitBody) (shiftTy (Succ Zero) b2') (SZ (Is (ECoer (shiftTy Zero l2') (shiftTy Zero r2'))) (HitCoer (Is (shiftCo Zero c2)) dc2Top)) hb2''
                                                                                                    nv1'' = noVarZeroLiftThinLocal (appendThin th [Zero]) b1 nv1
                                                                                                    nv2'' = noVarZeroLiftThinLocal (appendThin th [Zero]) b2 nv2
                                                                                                    shInst1 =
                                                                                                        case tyShapeInstCo (shiftTy (Succ Zero) b1') (CoVar Zero) nv1'' of
                                                                                                            Refl -> tyShapeShiftThin (liftThin (appendThin th [Zero])) b1
                                                                                                    shInst2 =
                                                                                                        case tyShapeInstCo (shiftTy (Succ Zero) b2') (shiftCo Zero c2) nv2'' of
                                                                                                            Refl -> tyShapeShiftThin (liftThin (appendThin th [Zero])) b2
                                                                                                    sr2'' =
                                                                                                        semRelIndexInvAt
                                                                                                            sig
                                                                                                            shB
                                                                                                            w''
                                                                                                            (instCo (shiftTy (Succ Zero) b1') (CoVar Zero))
                                                                                                            (instCo (shiftTy (Succ Zero) b2') (shiftCo Zero c2))
                                                                                                            (UApp u1 z)
                                                                                                            (UApp u2 z)
                                                                                                            fw''
                                                                                                            shInst1
                                                                                                            shInst2
                                                                                                            eqB''
                                                                                                            hbInst1
                                                                                                            hbInst2
                                                                                                            sr1''
                                                                                                 in case shiftTyThinInstCo [Zero] b2' c2 of
                                                                                                        Refl ->
                                                                                                            semRelStrengthenTopAt
                                                                                                                sig
                                                                                                                shB
                                                                                                                w'
                                                                                                                l1'
                                                                                                                r1'
                                                                                                                (instCo b2' c2)
                                                                                                                (UApp u1 z)
                                                                                                                (UApp u2 z)
                                                                                                                fw'
                                                                                                                we1'
                                                                                                                lr1
                                                                                                                sr2''
                )
semRelIndexInvAt _ ShLeaf _ _ _ _ _ _ _ _ _ _ _ sr = case sr of {}
semRelIndexInvAt _ ShMatchTy _ _ _ _ _ _ _ _ _ _ _ sr = case sr of {}
semRelIndexInvAt _ ShMultTy _ _ _ _ _ _ _ _ _ _ _ sr = case sr of {}
semRelIndexInvAt _ ShOther _ _ _ _ _ _ _ _ _ _ _ sr = case sr of {}

-- | Lemma 4 (index invariance / Cast-Inv) on 'SemRel'.
semRelIndexInv ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    TyEq sig w t1 t2 ->
    HasKind sig w t1 KType ->
    HasKind sig w t2 KType ->
    SemRel sig w t1 u1 u2 ->
    SemRel sig w t2 u1 u2
semRelIndexInv sig w t1 t2 u1 u2 fw (MkTyEq sh s1 s2 eq) hk1 hk2 (MkSemRel _ s1' sr) =
    case (s1, s1') of
        (Refl, Refl) -> MkSemRel sh s2 (semRelIndexInvAt sig sh w t1 t2 u1 u2 fw Refl s2 eq hk1 hk2 sr)

-- | Lemma 4' (coercion instance): substituting two coercions for the same binder preserves 'SemRel'.
semRelCoInst ::
    foreach (sig :: Sig) (w :: List Entry) (t1 :: Ty) (t2 :: Ty) (b :: Ty) (c1 :: Co) (c2 :: Co) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    CoHas sig w c1 t1 t2 ->
    CoHas sig w c2 t1 t2 ->
    FKinded sig (ECoer t1 t2 : w) b KType ->
    SemRel sig w (instCo b c1) u1 u2 ->
    SemRel sig w (instCo b c2) u1 u2
semRelCoInst sig w t1 t2 b c1 c2 u1 u2 fw dc1 dc2 fb sr =
    let hb = fKindedToHasKind fb
        hk1 = kindSubst sig Zero (ECoer t1 t2 : w) w (RANom c1) (ETy unitBody) b (SZ (Is (ECoer t1 t2)) (HitCoer (Is c1) dc1)) hb
        hk2 = kindSubst sig Zero (ECoer t1 t2 : w) w (RANom c2) (ETy unitBody) b (SZ (Is (ECoer t1 t2)) (HitCoer (Is c2) dc2)) hb
        eq12 = tyEqCoInstSame sig w t1 t2 b c1 c2 (worldCoerCtx fw) fb dc1 dc2
     in semRelIndexInv sig w (instCo b c1) (instCo b c2) u1 u2 fw eq12 hk1 hk2 sr

--------------------------------------------------------------------------------
-- Part 10: Lemma 6 (Bridges at closed fragment-F index kinds)
--------------------------------------------------------------------------------

-- | Extract a shared finite constructor tree from a 'GroundSettlement'.
groundSettlementTreeLocal :: foreach (d :: Nat) -> GroundSettlement sig dom d a b -> SameTree sig a b
groundSettlementTreeLocal d (GroundSettlement v _ (NatValue n) r1 r2) =
    SameTree (Succ n) (eraseE v) (natValueTree d n) r1 r2
groundSettlementTreeLocal d (GroundSettlement v _ BoolFalse r1 r2) =
    SameTree (Succ Zero) (eraseE v) (TreeCon (Succ d) Zero [] AllNil) r1 r2
groundSettlementTreeLocal d (GroundSettlement v _ BoolTrue r1 r2) =
    SameTree (Succ Zero) (eraseE v) (TreeCon (Succ d) (Succ Zero) [] AllNil) r1 r2

-- | Lemma 6(i) at ground datatypes: 'SemRel' implies 'IdxEq'.
semRelToIdxEqData ::
    foreach (sig :: Sig) (d :: Nat) (u1 :: U) (u2 :: U) ->
    GroundDecl sig dom d ->
    SemRel sig w (TCon d) u1 u2 ->
    IdxEq sig (KVal (TCon d)) u1 u2
semRelToIdxEqData sig d u1 u2 decl (MkSemRel _ Refl (SRGround gs)) =
    IEData decl (sameTreeObservations sig u1 u2 (groundSettlementTreeLocal d gs))

-- | Lemma 6(i) at ground logical arrows: 'SemRel' implies 'IdxEq'.
semRelToIdxEqFun ::
    foreach (sig :: Sig) (w :: List Entry) (d1 :: Nat) (d2 :: Nat) (u1 :: U) (u2 :: U) ->
    FunExtWorld sig w ->
    GroundDecl sig dom1 d1 ->
    GroundDecl sig dom2 d2 ->
    SemRel sig w (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon d1) (TCon d2)) u1 u2 ->
    IdxEq sig (KVal (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon d1) (TCon d2))) u1 u2
semRelToIdxEqFun sig w d1 d2 u1 u2 fw decl1 decl2 (MkSemRel _ Refl (SRArr _ _ appFn)) =
    IEFun
        decl1
        decl2
        ( \arg val ->
            case appFn (eraseE arg) (eraseE arg) (groundEnt sig w d1 arg fw decl1 val) of
                SRGround gs -> sameTreeObservations sig (UApp u1 (eraseE arg)) (UApp u2 (eraseE arg)) (groundSettlementTreeLocal d2 gs)
        )

-- | Lemma 6(ii) at ground datatypes: a settling left term and 'IdxEq' yield 'SemRel'.
idxEqToSemRelData ::
    foreach (sig :: Sig) (w :: List Entry) (d :: Nat) (u1 :: U) (u2 :: U) ->
    GroundDecl sig dom d ->
    GroundSettlement sig dom d u1 u1 ->
    IdxEq sig (KVal (TCon d)) u1 u2 ->
    SemRel sig w (TCon d) u1 u2
idxEqToSemRelData sig _ d u1 u2 decl (GroundSettlement v decl1 val r1 _) (IEData decl2 obs) =
    case groundDeclUnique decl decl1 of
        Refl -> case groundDeclUnique decl decl2 of
            Refl ->
                let r2 = case val of
                        NatValue n ->
                            let tree = natValueTree d n
                                agr = observeTrans (Succ n) (observeJoin sig (Succ n) (eraseE v) u1 (MkJoin StarRefl r1)) (obs (Succ n))
                             in reachesObservedTree tree agr
                        BoolFalse ->
                            let tree = TreeCon (Succ d) Zero [] AllNil
                                agr = observeTrans (Succ Zero) (observeJoin sig (Succ Zero) (eraseE v) u1 (MkJoin StarRefl r1)) (obs (Succ Zero))
                             in reachesObservedTree tree agr
                        BoolTrue ->
                            let tree = TreeCon (Succ d) (Succ Zero) [] AllNil
                                agr = observeTrans (Succ Zero) (observeJoin sig (Succ Zero) (eraseE v) u1 (MkJoin StarRefl r1)) (obs (Succ Zero))
                             in reachesObservedTree tree agr
                 in MkSemRel (ShCon d) Refl (SRGround (GroundSettlement v decl val r1 r2))

--------------------------------------------------------------------------------
-- Part 11: Lemma 8 (Closing pairs, weakening, diagonals, and lookup)
--------------------------------------------------------------------------------

-- | Semantic relation between the two entries of a closing pair at one context binder.
type EntryRel :: Sig -> List Entry -> Entry -> Entry -> CloseItem -> CloseItem -> Type
data EntryRel sig w en1 en2 ci1 ci2 where
    ERelTerm ::
        forall sig w.
        foreach (a1 :: Ty) (a2 :: Ty) (e1 :: Expr) (e2 :: Expr) ->
        isSizeTy a1 :~: False ->
        isSizeTy a2 :~: False ->
        HasKind sig w a1 KType ->
        HasKind sig w a2 KType ->
        HasType sig w e1 a1 ->
        HasType sig w e2 a2 ->
        TyEq sig w a1 a2 ->
        SemRel sig w a1 (eraseE e1) (eraseE e2) ->
        EntryRel sig w (ETerm a1) (ETerm a2) (MkCloseItem (RANom (CoRefl unitBody)) e1) (MkCloseItem (RANom (CoRefl unitBody)) e2)
    ERelRet ::
        forall sig w.
        foreach (a1 :: Ty) (a2 :: Ty) (e1 :: Expr) (e2 :: Expr) ->
        isSizeTy a1 :~: False ->
        isSizeTy a2 :~: False ->
        HasKind sig w a1 KType ->
        HasKind sig w a2 KType ->
        HasType sig w e1 a1 ->
        HasType sig w e2 a2 ->
        TyEq sig w a1 a2 ->
        SemRel sig w a1 (eraseE e1) (eraseE e2) ->
        EntryRel sig w (ERet a1) (ERet a2) (MkCloseItem (RANom (CoRefl unitBody)) e1) (MkCloseItem (RANom (CoRefl unitBody)) e2)
    ERelCoer ::
        forall sig w kl1 kr1 kl2 kr2.
        foreach (l1 :: Ty) (r1 :: Ty) (l2 :: Ty) (r2 :: Ty) (co1 :: Co) (co2 :: Co) ->
        HasKind sig w l1 kl1 ->
        HasKind sig w r1 kr1 ->
        HasKind sig w l2 kl2 ->
        HasKind sig w r2 kr2 ->
        CoHas sig w co1 l1 r1 ->
        CoHas sig w co2 l2 r2 ->
        TyEq sig w l1 l2 ->
        TyEq sig w r1 r2 ->
        TyEq sig w l1 r1 ->
        EntryRel sig w (ECoer l1 r1) (ECoer l2 r2) (MkCloseItem (RANom co1) (ETy unitBody)) (MkCloseItem (RANom co2) (ETy unitBody))

-- | Closing pair @(sl1, sl2)@ closing local context @g@ over base world @w0@ into world @w@.
type ClosingPair :: Sig -> List Entry -> List Entry -> List Entry -> Thin -> List CloseItem -> List CloseItem -> Type
data ClosingPair sig g w0 w th sl1 sl2 where
    CPId ::
        FunExtWorld sig w0 ->
        WorldWk sig th w0 w ->
        ClosingPair sig [] w0 w th [] []
    CPCons ::
        forall sig w0 w th g sl1 sl2 ci1 ci2.
        foreach (en :: Entry) ->
        ClosingPair sig g w0 w th sl1 sl2 ->
        EntryRel sig w (actEntryThin th Zero sl1 en) (actEntryThin th Zero sl2 en) ci1 ci2 ->
        ClosingPair sig (en : g) w0 w th (ci1 : sl1) (ci2 : sl2)

-- | Extract the target semantic world of a 'ClosingPair'.
closingPairWorld :: foreach (sig :: Sig) (w0 :: List Entry) -> ClosingPair sig g w0 w th sl1 sl2 -> FunExtWorld sig w
closingPairWorld sig w0 (CPId fw0 ww) = worldWkTarget sig w0 fw0 ww
closingPairWorld sig w0 (CPCons _ rest _) = closingPairWorld sig w0 rest

-- | Extract the left runtime 'CloseSub' from a 'ClosingPair'.
closingPairLeft :: ClosingPair sig g w0 w th sl1 sl2 -> CloseSub Runtime sig g w0 w th sl1
closingPairLeft (CPId _ ww) = CSId (worldWkToCoerWk ww)
closingPairLeft (CPCons en rest (ERelTerm _ _ e1 _ ns1 _ _ _ de1 _ _ _)) = CSCons (Is en) (closingPairLeft rest) (CHTerm (Is e1) ns1 de1)
closingPairLeft (CPCons en rest (ERelRet _ _ e1 _ ns1 _ _ _ de1 _ _ _)) = CSCons (Is en) (closingPairLeft rest) (CHRet (Is e1) ns1 de1)
closingPairLeft (CPCons en rest (ERelCoer _ _ _ _ co1 _ _ _ _ _ dc1 _ _ _ _)) = CSCons (Is en) (closingPairLeft rest) (CHCoer (Is co1) dc1)

-- | Extract the right runtime 'CloseSub' from a 'ClosingPair'.
closingPairRight :: ClosingPair sig g w0 w th sl1 sl2 -> CloseSub Runtime sig g w0 w th sl2
closingPairRight (CPId _ ww) = CSId (worldWkToCoerWk ww)
closingPairRight (CPCons en rest (ERelTerm _ _ _ e2 _ ns2 _ _ _ de2 _ _)) = CSCons (Is en) (closingPairRight rest) (CHTerm (Is e2) ns2 de2)
closingPairRight (CPCons en rest (ERelRet _ _ _ e2 _ ns2 _ _ _ de2 _ _)) = CSCons (Is en) (closingPairRight rest) (CHRet (Is e2) ns2 de2)
closingPairRight (CPCons en rest (ERelCoer _ _ _ _ _ co2 _ _ _ _ _ dc2 _ _ _)) = CSCons (Is en) (closingPairRight rest) (CHCoer (Is co2) dc2)

-- | Helper: thinning distributes into 'ETerm'.
shiftEntryTermThinLocal :: foreach (th :: Thin) (a :: Ty) -> shiftEntryThin th (ETerm a) :~: ETerm (shiftTyThin th a)
shiftEntryTermThinLocal [] _ = Refl
shiftEntryTermThinLocal (c : cs) a = shiftEntryTermThinLocal cs (shiftTy c a)

-- | Helper: thinning @RANom (CoRefl unitBody)@ is the identity.
shiftRArgUnitThinLocal :: foreach (th :: Thin) -> shiftRArgThin th (RANom (CoRefl unitBody)) :~: RANom (CoRefl unitBody)
shiftRArgUnitThinLocal [] = Refl
shiftRArgUnitThinLocal (_ : cs) = shiftRArgUnitThinLocal cs

-- | Helper: thinning @ETy unitBody@ is the identity.
shiftETyUnitThinLocal :: foreach (th :: Thin) -> shiftEThin th (ETy unitBody) :~: ETy unitBody
shiftETyUnitThinLocal [] = Refl
shiftETyUnitThinLocal (_ : cs) = shiftETyUnitThinLocal cs

-- | Helper: thinning distributes into 'RANom'.
shiftRArgNomThinLocal :: foreach (th :: Thin) (co :: Co) -> shiftRArgThin th (RANom co) :~: RANom (shiftCoThin th co)
shiftRArgNomThinLocal [] _ = Refl
shiftRArgNomThinLocal (c : cs) co = shiftRArgNomThinLocal cs (shiftCo c co)

-- | Weaken a single 'EntryRel' across any semantic world weakening.
entryRelWk ::
    foreach (sig :: Sig) (w :: List Entry) (w' :: List Entry) (th :: Thin) (en1 :: Entry) (en2 :: Entry) (ci1 :: CloseItem) (ci2 :: CloseItem) ->
    FunExtWorld sig w ->
    WorldWk sig th w w' ->
    EntryRel sig w en1 en2 ci1 ci2 ->
    EntryRel sig w' (shiftEntryThin th en1) (shiftEntryThin th en2) (shiftCloseItemThin th ci1) (shiftCloseItemThin th ci2)
entryRelWk sig w w' th (ETerm _) (ETerm _) (MkCloseItem _ _) (MkCloseItem _ _) fw ww (ERelTerm a1 a2 e1 e2 ns1 ns2 hk1 hk2 de1 de2 eq12 sr) =
    let cc = worldCoerCtx fw
        wk = worldWkToCoerWk ww
        c1 = coerCtxClosedTy sig w e1 cc de1
        c2 = coerCtxClosedTy sig w e2 cc de2
     in case shiftKindThinTypeLocal th of
            Refl -> case shiftEntryTermThinLocal th a1 of
                Refl -> case shiftEntryTermThinLocal th a2 of
                    Refl -> case shiftRArgUnitThinLocal th of
                        Refl -> case isSizeTyShiftThin th a1 of
                            Refl -> case isSizeTyShiftThin th a2 of
                                Refl -> case eraseShiftEThinClosed th e1 c1 of
                                    Refl -> case eraseShiftEThinClosed th e2 c2 of
                                        Refl ->
                                            ERelTerm
                                                (shiftTyThin th a1)
                                                (shiftTyThin th a2)
                                                (shiftEThin th e1)
                                                (shiftEThin th e2)
                                                ns1
                                                ns2
                                                (coerWkKind sig w a1 wk hk1)
                                                (coerWkKind sig w a2 wk hk2)
                                                (coerWkTy sig w e1 wk de1)
                                                (coerWkTy sig w e2 wk de2)
                                                (tyEqWk sig w w' th a1 a2 cc wk eq12)
                                                (semRelWk sig w w' th a1 (eraseE e1) (eraseE e2) fw ww sr)
entryRelWk sig w w' th (ERet _) (ERet _) (MkCloseItem _ _) (MkCloseItem _ _) fw ww (ERelRet a1 a2 e1 e2 ns1 ns2 hk1 hk2 de1 de2 eq12 sr) =
    let cc = worldCoerCtx fw
        wk = worldWkToCoerWk ww
        c1 = coerCtxClosedTy sig w e1 cc de1
        c2 = coerCtxClosedTy sig w e2 cc de2
     in case shiftKindThinTypeLocal th of
            Refl -> case shiftEntryRetThin th a1 of
                Refl -> case shiftEntryRetThin th a2 of
                    Refl -> case shiftRArgUnitThinLocal th of
                        Refl -> case isSizeTyShiftThin th a1 of
                            Refl -> case isSizeTyShiftThin th a2 of
                                Refl -> case eraseShiftEThinClosed th e1 c1 of
                                    Refl -> case eraseShiftEThinClosed th e2 c2 of
                                        Refl ->
                                            ERelRet
                                                (shiftTyThin th a1)
                                                (shiftTyThin th a2)
                                                (shiftEThin th e1)
                                                (shiftEThin th e2)
                                                ns1
                                                ns2
                                                (coerWkKind sig w a1 wk hk1)
                                                (coerWkKind sig w a2 wk hk2)
                                                (coerWkTy sig w e1 wk de1)
                                                (coerWkTy sig w e2 wk de2)
                                                (tyEqWk sig w w' th a1 a2 cc wk eq12)
                                                (semRelWk sig w w' th a1 (eraseE e1) (eraseE e2) fw ww sr)
entryRelWk sig w w' th (ECoer _ _) (ECoer _ _) (MkCloseItem (RANom _) _) (MkCloseItem (RANom _) _) fw ww (ERelCoer l1 r1 l2 r2 co1 co2 hl1 hr1 hl2 hr2 dc1 dc2 eqL eqR eqLR) =
    let cc = worldCoerCtx fw
        wk = worldWkToCoerWk ww
     in case shiftEntryCoerThin th l1 r1 of
            Refl -> case shiftEntryCoerThin th l2 r2 of
                Refl -> case shiftETyUnitThinLocal th of
                    Refl -> case shiftRArgNomThinLocal th co1 of
                        Refl -> case shiftRArgNomThinLocal th co2 of
                            Refl ->
                                ERelCoer
                                    (shiftTyThin th l1)
                                    (shiftTyThin th r1)
                                    (shiftTyThin th l2)
                                    (shiftTyThin th r2)
                                    (shiftCoThin th co1)
                                    (shiftCoThin th co2)
                                    (coerWkKind sig w l1 wk hl1)
                                    (coerWkKind sig w r1 wk hr1)
                                    (coerWkKind sig w l2 wk hl2)
                                    (coerWkKind sig w r2 wk hr2)
                                    (coerWkCo sig w co1 wk dc1)
                                    (coerWkCo sig w co2 wk dc2)
                                    (tyEqWk sig w w' th l1 l2 cc wk eqL)
                                    (tyEqWk sig w w' th r1 r2 cc wk eqR)
                                    (tyEqWk sig w w' th l1 r1 cc wk eqLR)

-- | Weaken a 'ClosingPair' across any semantic world weakening.
closingPairWk ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (w' :: List Entry) (th1 :: Thin) (th2 :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) ->
    WorldWk sig th2 w w' ->
    ClosingPair sig g w0 w th1 sl1 sl2 ->
    ClosingPair sig g w0 w' (appendThin th1 th2) (shiftCloseSubThin th2 sl1) (shiftCloseSubThin th2 sl2)
closingPairWk _ [] _ _ _ _ _ [] [] ww2 (CPId fw0 ww1) = CPId fw0 (worldWkComp ww1 ww2)
closingPairWk sig (_ : g) w0 w w' th1 th2 (ci1 : sl1) (ci2 : sl2) ww2 (CPCons en rest er) =
    let fw = closingPairWorld sig w0 rest
        rest' = closingPairWk sig g w0 w w' th1 th2 sl1 sl2 ww2 rest
     in case liftThinNZero th2 of
            Refl -> case actEntryThinWk th1 th2 Zero sl1 en of
                Refl -> case actEntryThinWk th1 th2 Zero sl2 en of
                    Refl -> CPCons en rest' (entryRelWk sig w w' th2 (actEntryThin th1 Zero sl1 en) (actEntryThin th1 Zero sl2 en) ci1 ci2 fw ww2 er)

-- | Lemma 8 (left diagonal): @(sl1, sl2)@ yields the diagonal closing pair @(sl1, sl1)@.
closingPairDiagLeft ::
    foreach (sig :: Sig) (w0 :: List Entry) (w :: List Entry) ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl1 sl1
closingPairDiagLeft _ _ _ (CPId fw0 ww) = CPId fw0 ww
closingPairDiagLeft sig w0 w (CPCons en rest er) =
    let rest' = closingPairDiagLeft sig w0 w rest
     in case er of
            ERelTerm a1 _ e1 e2 ns1 _ hk1 _ de1 _ _ sr ->
                let sr11 = semRelTrans sig w a1 (eraseE e1) (eraseE e2) (eraseE e1) sr (semRelSym sig w a1 (eraseE e1) (eraseE e2) sr)
                 in CPCons en rest' (ERelTerm a1 a1 e1 e1 ns1 ns1 hk1 hk1 de1 de1 (tyEqRefl sig w a1) sr11)
            ERelRet a1 _ e1 e2 ns1 _ hk1 _ de1 _ _ sr ->
                let sr11 = semRelTrans sig w a1 (eraseE e1) (eraseE e2) (eraseE e1) sr (semRelSym sig w a1 (eraseE e1) (eraseE e2) sr)
                 in CPCons en rest' (ERelRet a1 a1 e1 e1 ns1 ns1 hk1 hk1 de1 de1 (tyEqRefl sig w a1) sr11)
            ERelCoer l1 r1 _ _ co1 _ hl1 hr1 _ _ dc1 _ _ _ eqLR1 ->
                CPCons en rest' (ERelCoer l1 r1 l1 r1 co1 co1 hl1 hr1 hl1 hr1 dc1 dc1 (tyEqRefl sig w l1) (tyEqRefl sig w r1) eqLR1)

-- | Lemma 8 (right diagonal): @(sl1, sl2)@ yields the diagonal closing pair @(sl2, sl2)@.
closingPairDiagRight ::
    foreach (sig :: Sig) (w0 :: List Entry) (w :: List Entry) ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl2 sl2
closingPairDiagRight _ _ _ (CPId fw0 ww) = CPId fw0 ww
closingPairDiagRight sig w0 w (CPCons en rest er) =
    let fw = closingPairWorld sig w0 rest
        cc = worldCoerCtx fw
        rest' = closingPairDiagRight sig w0 w rest
     in case er of
            ERelTerm a1 a2 e1 e2 _ ns2 hk1 hk2 _ de2 eq12 sr ->
                let sr2 = semRelIndexInv sig w a1 a2 (eraseE e1) (eraseE e2) fw eq12 hk1 hk2 sr
                    sr22 = semRelTrans sig w a2 (eraseE e2) (eraseE e1) (eraseE e2) (semRelSym sig w a2 (eraseE e1) (eraseE e2) sr2) sr2
                 in CPCons en rest' (ERelTerm a2 a2 e2 e2 ns2 ns2 hk2 hk2 de2 de2 (tyEqRefl sig w a2) sr22)
            ERelRet a1 a2 e1 e2 _ ns2 hk1 hk2 _ de2 eq12 sr ->
                let sr2 = semRelIndexInv sig w a1 a2 (eraseE e1) (eraseE e2) fw eq12 hk1 hk2 sr
                    sr22 = semRelTrans sig w a2 (eraseE e2) (eraseE e1) (eraseE e2) (semRelSym sig w a2 (eraseE e1) (eraseE e2) sr2) sr2
                 in CPCons en rest' (ERelRet a2 a2 e2 e2 ns2 ns2 hk2 hk2 de2 de2 (tyEqRefl sig w a2) sr22)
            ERelCoer l1 r1 l2 r2 _ co2 _ _ hl2 hr2 _ dc2 eqL eqR eqLR1 ->
                let eqLR2 = tyEqTrans sig w l2 l1 r2 cc (tyEqSym sig w l1 l2 cc eqL) (tyEqTrans sig w l1 r1 r2 cc eqLR1 eqR)
                 in CPCons en rest' (ERelCoer l2 r2 l2 r2 co2 co2 hl2 hr2 hl2 hr2 dc2 dc2 (tyEqRefl sig w l2) (tyEqRefl sig w r2) eqLR2)

-- | Symmetry of 'ClosingPair'.
closingPairSym ::
    foreach (sig :: Sig) (w0 :: List Entry) (w :: List Entry) ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    ClosingPair sig g w0 w th sl2 sl1
closingPairSym _ _ _ (CPId fw0 ww) = CPId fw0 ww
closingPairSym sig w0 w (CPCons en rest er) =
    let fw = closingPairWorld sig w0 rest
        cc = worldCoerCtx fw
        rest' = closingPairSym sig w0 w rest
     in case er of
            ERelTerm a1 a2 e1 e2 ns1 ns2 hk1 hk2 de1 de2 eq12 sr ->
                let sr2 = semRelSym sig w a2 (eraseE e1) (eraseE e2) (semRelIndexInv sig w a1 a2 (eraseE e1) (eraseE e2) fw eq12 hk1 hk2 sr)
                 in CPCons en rest' (ERelTerm a2 a1 e2 e1 ns2 ns1 hk2 hk1 de2 de1 (tyEqSym sig w a1 a2 cc eq12) sr2)
            ERelRet a1 a2 e1 e2 ns1 ns2 hk1 hk2 de1 de2 eq12 sr ->
                let sr2 = semRelSym sig w a2 (eraseE e1) (eraseE e2) (semRelIndexInv sig w a1 a2 (eraseE e1) (eraseE e2) fw eq12 hk1 hk2 sr)
                 in CPCons en rest' (ERelRet a2 a1 e2 e1 ns2 ns1 hk2 hk1 de2 de1 (tyEqSym sig w a1 a2 cc eq12) sr2)
            ERelCoer l1 r1 l2 r2 co1 co2 hl1 hr1 hl2 hr2 dc1 dc2 eqL eqR eqLR1 ->
                let eqLR2 = tyEqTrans sig w l2 l1 r2 cc (tyEqSym sig w l1 l2 cc eqL) (tyEqTrans sig w l1 r1 r2 cc eqLR1 eqR)
                 in CPCons en rest' (ERelCoer l2 r2 l1 r1 co2 co1 hl2 hr2 hl1 hr1 dc2 dc1 (tyEqSym sig w l1 l2 cc eqL) (tyEqSym sig w r1 r2 cc eqR) eqLR2)

-- | Result of looking up a context entry in a 'ClosingPair'.
type ClosingHit :: Sig -> List Entry -> Thin -> List CloseItem -> List CloseItem -> Nat -> Entry -> Type
data ClosingHit sig w th sl1 sl2 x en where
    CHitTerm ::
        isSizeTy (actTyThin th Zero sl1 a) :~: False ->
        isSizeTy (actTyThin th Zero sl2 a) :~: False ->
        HasKind sig w (actTyThin th Zero sl1 a) KType ->
        HasKind sig w (actTyThin th Zero sl2 a) KType ->
        HasType sig w (actEThin th Zero sl1 (EVar x)) (actTyThin th Zero sl1 a) ->
        HasType sig w (actEThin th Zero sl2 (EVar x)) (actTyThin th Zero sl2 a) ->
        TyEq sig w (actTyThin th Zero sl1 a) (actTyThin th Zero sl2 a) ->
        SemRel sig w (actTyThin th Zero sl1 a) (eraseE (actEThin th Zero sl1 (EVar x))) (eraseE (actEThin th Zero sl2 (EVar x))) ->
        ClosingHit sig w th sl1 sl2 x (ETerm a)
    CHitRet ::
        isSizeTy (actTyThin th Zero sl1 a) :~: False ->
        isSizeTy (actTyThin th Zero sl2 a) :~: False ->
        HasKind sig w (actTyThin th Zero sl1 a) KType ->
        HasKind sig w (actTyThin th Zero sl2 a) KType ->
        HasType sig w (actEThin th Zero sl1 (EVar x)) (actTyThin th Zero sl1 a) ->
        HasType sig w (actEThin th Zero sl2 (EVar x)) (actTyThin th Zero sl2 a) ->
        TyEq sig w (actTyThin th Zero sl1 a) (actTyThin th Zero sl2 a) ->
        SemRel sig w (actTyThin th Zero sl1 a) (eraseE (actEThin th Zero sl1 (EVar x))) (eraseE (actEThin th Zero sl2 (EVar x))) ->
        ClosingHit sig w th sl1 sl2 x (ERet a)
    CHitCoer ::
        TyEq sig w (actTyThin th Zero sl1 l) (actTyThin th Zero sl2 l) ->
        TyEq sig w (actTyThin th Zero sl1 r) (actTyThin th Zero sl2 r) ->
        TyEq sig w (actTyThin th Zero sl1 l) (actTyThin th Zero sl1 r) ->
        ClosingHit sig w th sl1 sl2 x (ECoer l r)

-- | Helper: shifting @shiftReplN c r@ at @i <= c@ equals @shiftReplN (Succ c) r@.
shiftReplAtLe :: foreach (i :: Nat) (c :: Nat) (r :: Repl) -> LE i c -> shiftRepl i (shiftReplN c r) :~: shiftReplN (Succ c) r
shiftReplAtLe Zero _ _ LEZero = Refl
shiftReplAtLe (Succ i) (Succ c) r (LESucc le) =
    case shiftShiftRepl @Zero @i LEZero (shiftReplN c r) of
        Refl -> case shiftReplAtLe i c r le of Refl -> Refl

-- | Helper: shifting a type at @i <= c@ commutes with @shiftTyThin (liftThinN c th)@.
shiftTyThinLiftComm ::
    foreach (i :: Nat) (c :: Nat) (th :: Thin) (t :: Ty) ->
    LE i c ->
    shiftTyThin (liftThinN (Succ c) th) (shiftTy i t) :~: shiftTy i (shiftTyThin (liftThinN c th) t)
shiftTyThinLiftComm _ _ [] _ _ = Refl
shiftTyThinLiftComm i c (c0 : cs) t le =
    case shiftShiftTy @i @(addNat c c0) (leTrans le (leAddNatR c c0)) t of
        Refl -> shiftTyThinLiftComm i c cs (shiftTy (addNat c c0) t) le

-- | Helper: shifting an expression at @i <= c@ commutes with @shiftEThin (liftThinN c th)@.
shiftEThinLiftComm ::
    foreach (i :: Nat) (c :: Nat) (th :: Thin) (e :: Expr) ->
    LE i c ->
    shiftEThin (liftThinN (Succ c) th) (shiftE i e) :~: shiftE i (shiftEThin (liftThinN c th) e)
shiftEThinLiftComm _ _ [] _ _ = Refl
shiftEThinLiftComm i c (c0 : cs) e le =
    case shiftShiftE @i @(addNat c c0) (leTrans le (leAddNatR c c0)) e of
        Refl -> shiftEThinLiftComm i c cs (shiftE (addNat c c0) e) le

-- | Helper: shifting a type at @i <= c@ commutes with @actTyThin th c sl@.
actTyThinShiftComm ::
    foreach (i :: Nat) (c :: Nat) (th :: Thin) (sl :: List CloseItem) (t :: Ty) ->
    LE i c ->
    actTyThin th (Succ c) sl (shiftTy i t) :~: shiftTy i (actTyThin th c sl t)
actTyThinShiftComm i c th [] t le = shiftTyThinLiftComm i c th t le
actTyThinShiftComm i c th (item : rest) t le =
    case actTyThinShiftComm i (Succ c) th rest t (leSuccR le) of
        Refl -> case shiftReplAtLe i c (closeItemRepl item) le of
            Refl -> shiftSubstTy i c le (shiftReplN c (closeItemRepl item)) (actTyThin th (Succ c) rest t)

-- | Helper: shifting an expression at @i <= c@ commutes with @actEThin th c sl@.
actEThinShiftComm ::
    foreach (i :: Nat) (c :: Nat) (th :: Thin) (sl :: List CloseItem) (e :: Expr) ->
    LE i c ->
    actEThin th (Succ c) sl (shiftE i e) :~: shiftE i (actEThin th c sl e)
actEThinShiftComm i c th [] e le = shiftEThinLiftComm i c th e le
actEThinShiftComm i c th (item : rest) e le =
    case actEThinShiftComm i (Succ c) th rest e (leSuccR le) of
        Refl -> case shiftReplAtLe i c (closeItemRepl item) le of
            Refl -> shiftSubstE i c le (shiftReplN c (closeItemRepl item)) (actEThin th (Succ c) rest e)

-- | Helper: @actTyThin th Zero (ci : sl) (shiftTy Zero t) :~: actTyThin th Zero sl t@.
actTyThinConsShift ::
    foreach (th :: Thin) (ci :: CloseItem) (sl :: List CloseItem) (t :: Ty) ->
    actTyThin th Zero (ci : sl) (shiftTy Zero t) :~: actTyThin th Zero sl t
actTyThinConsShift th ci sl t =
    case actTyThinShiftComm Zero Zero th sl t LEZero of
        Refl -> substShiftTy Zero (closeItemRepl ci) (actTyThin th Zero sl t)

-- | Helper: @actEThin th Zero (ci : sl) (shiftE Zero e) :~: actEThin th Zero sl e@.
actEThinConsShift ::
    foreach (th :: Thin) (ci :: CloseItem) (sl :: List CloseItem) (e :: Expr) ->
    actEThin th Zero (ci : sl) (shiftE Zero e) :~: actEThin th Zero sl e
actEThinConsShift th ci sl e =
    case actEThinShiftComm Zero Zero th sl e LEZero of
        Refl -> substShiftE Zero (closeItemRepl ci) (actEThin th Zero sl e)

-- | Helper: @actEThin th (Succ c) sl (EVar Zero) :~: EVar Zero@.
actEThinVarZeroAbove ::
    foreach (c :: Nat) (th :: Thin) (sl :: List CloseItem) ->
    actEThin th (Succ c) sl (EVar Zero) :~: EVar Zero
actEThinVarZeroAbove c th [] =
    case liftThinNSucc c th of
        Refl -> go (liftThinN c th)
  where
    go :: foreach (th0 :: Thin) -> shiftEThin (liftThin th0) (EVar Zero) :~: EVar Zero
    go [] = Refl
    go (_ : cs) = go cs
actEThinVarZeroAbove c th (_ : rest) =
    case actEThinVarZeroAbove (Succ c) th rest of Refl -> Refl

-- | Helper: @actEThin th Zero (MkCloseItem k0 e0 : sl) (EVar Zero) :~: e0@.
actEThinConsVarZero ::
    foreach (th :: Thin) (k0 :: RArg) (e0 :: Expr) (sl :: List CloseItem) ->
    actEThin th Zero (MkCloseItem k0 e0 : sl) (EVar Zero) :~: e0
actEThinConsVarZero th _ _ sl =
    case actEThinVarZeroAbove Zero th sl of Refl -> Refl

-- | Helper: @actEntryThin th c sl (ETerm a) :~: ETerm (actTyThin th c sl a)@.
actEntryThinTermLocal ::
    foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) ->
    actEntryThin th c sl (ETerm a) :~: ETerm (actTyThin th c sl a)
actEntryThinTermLocal th c [] a = shiftEntryTermThinLocal (liftThinN c th) a
actEntryThinTermLocal th c (_ : rest) a =
    case actEntryThinTermLocal th (Succ c) rest a of Refl -> Refl

-- | Helper: recover the looked-up entry from a 'LookupEntry' witness.
lookupEntryOfLocal :: foreach (g :: List Entry) -> LookupEntry g x en -> Is en
lookupEntryOfLocal (en : _) EHere = Is (shiftEntry Zero en)
lookupEntryOfLocal (_ : g) (EThere l) = case lookupEntryOfLocal g l of Is en -> Is (shiftEntry Zero en)

-- | Every entry looked up in a coercion-only context is an 'ECoer'.
coerCtxLookupIsCoer ::
    foreach (w :: List Entry) (x :: Nat) (en :: Entry) ->
    CoerCtx w ->
    LookupEntry w x en ->
    IsCoerLookup en
coerCtxLookupIsCoer [] _ _ CoerCtxNil l = case l of {}
coerCtxLookupIsCoer (ECoer l0 r0 : _) Zero _ (CoerCtxCons _) EHere = IsCoerLookup (shiftTy Zero l0) (shiftTy Zero r0) Refl
coerCtxLookupIsCoer (_ : w) (Succ x) _ (CoerCtxCons cc) (EThere l) =
    case lookupEntryOfLocal w l of
        Is en0 -> case coerCtxLookupIsCoer w x en0 cc l of
            IsCoerLookup l0 r0 Refl -> IsCoerLookup (shiftTy Zero l0) (shiftTy Zero r0) Refl

-- | Witness that a looked-up entry is an 'ECoer'.
type IsCoerLookup :: Entry -> Type
data IsCoerLookup en where
    IsCoerLookup :: forall en. foreach (l :: Ty) (r :: Ty) -> en :~: ECoer l r -> IsCoerLookup en

-- | Look up a context entry in a 'ClosingPair' (for the @EVar@ and @CVar@ cases of T-sem).
closingPairLookup ::
    foreach (sig :: Sig) (g :: List Entry) (w0 :: List Entry) (w :: List Entry) (th :: Thin) (sl1 :: List CloseItem) (sl2 :: List CloseItem) (x :: Nat) (en :: Entry) ->
    ClosingPair sig g w0 w th sl1 sl2 ->
    LookupEntry (appendCtx g w0) x en ->
    ClosingHit sig w th sl1 sl2 x en
closingPairLookup sig [] w0 w th [] [] x en (CPId fw0 ww) lk =
    case coerCtxLookupIsCoer w0 x en (worldCoerCtx fw0) lk of
        IsCoerLookup l r Refl ->
            let eq0 = worldLookupEq sig w0 fw0 lk
                eqW = tyEqWk sig w0 w th l r (worldCoerCtx fw0) (worldWkToCoerWk ww) eq0
             in case liftThinNZero th of
                    Refl -> CHitCoer (tyEqRefl sig w (shiftTyThin th l)) (tyEqRefl sig w (shiftTyThin th r)) eqW
closingPairLookup sig (en0 : _) _ _ th (ci1 : sl1) (ci2 : sl2) Zero _ (CPCons _ _ er) EHere =
    case en0 of
        ETerm a0 ->
            case actEntryThinTermLocal th Zero sl1 a0 of
                Refl -> case actEntryThinTermLocal th Zero sl2 a0 of
                    Refl -> case er of
                        ERelTerm _ _ e1 e2 ns1 ns2 hk1 hk2 de1 de2 eq12 sr ->
                            case actTyThinConsShift th ci1 sl1 a0 of
                                Refl -> case actTyThinConsShift th ci2 sl2 a0 of
                                    Refl -> case actEThinConsVarZero th (RANom (CoRefl unitBody)) e1 sl1 of
                                        Refl -> case actEThinConsVarZero th (RANom (CoRefl unitBody)) e2 sl2 of
                                            Refl -> CHitTerm ns1 ns2 hk1 hk2 de1 de2 eq12 sr
        ERet a0 ->
            case actEntryThinRet th Zero sl1 a0 of
                Refl -> case actEntryThinRet th Zero sl2 a0 of
                    Refl -> case er of
                        ERelRet _ _ e1 e2 ns1 ns2 hk1 hk2 de1 de2 eq12 sr ->
                            case actTyThinConsShift th ci1 sl1 a0 of
                                Refl -> case actTyThinConsShift th ci2 sl2 a0 of
                                    Refl -> case actEThinConsVarZero th (RANom (CoRefl unitBody)) e1 sl1 of
                                        Refl -> case actEThinConsVarZero th (RANom (CoRefl unitBody)) e2 sl2 of
                                            Refl -> CHitRet ns1 ns2 hk1 hk2 de1 de2 eq12 sr
        ECoer l0 r0 ->
            case actEntryThinCoer th Zero sl1 l0 r0 of
                Refl -> case actEntryThinCoer th Zero sl2 l0 r0 of
                    Refl -> case er of
                        ERelCoer _ _ _ _ _ _ _ _ _ _ _ _ eqL eqR eqLR ->
                            case actTyThinConsShift th ci1 sl1 l0 of
                                Refl -> case actTyThinConsShift th ci2 sl2 l0 of
                                    Refl -> case actTyThinConsShift th ci1 sl1 r0 of
                                        Refl -> case actTyThinConsShift th ci2 sl2 r0 of
                                            Refl -> CHitCoer eqL eqR eqLR
        EType k -> case actEntryThinTypeLocal th Zero sl1 k of Refl -> case er of {}
        ETypeR a -> case actEntryThinTypeRLocal th Zero sl1 a of Refl -> case er of {}
        ECoerR a b -> case actEntryThinCoerRLocal th Zero sl1 a b of Refl -> case er of {}
        ESizeOrd p -> case actEntryThinSizeOrdLocal th Zero sl1 p of Refl -> case er of {}
        ESizeSub a b -> case actEntryThinSizeSubLocal th Zero sl1 a b of Refl -> case er of {}
closingPairLookup sig (_ : g) w0 w th (ci1 : sl1) (ci2 : sl2) (Succ x) _ (CPCons _ rest _) (EThere lk) =
    case lookupEntryOfLocal (appendCtx g w0) lk of
        Is en' -> case closingPairLookup sig g w0 w th sl1 sl2 x en' rest lk of
            CHitTerm ns1 ns2 hk1 hk2 de1 de2 eq12 sr ->
                case en' of
                    ETerm a' ->
                        case actTyThinConsShift th ci1 sl1 a' of
                            Refl -> case actTyThinConsShift th ci2 sl2 a' of
                                Refl -> case actEThinConsShift th ci1 sl1 (EVar x) of
                                    Refl -> case actEThinConsShift th ci2 sl2 (EVar x) of
                                        Refl -> CHitTerm ns1 ns2 hk1 hk2 de1 de2 eq12 sr
            CHitRet ns1 ns2 hk1 hk2 de1 de2 eq12 sr ->
                case en' of
                    ERet a' ->
                        case actTyThinConsShift th ci1 sl1 a' of
                            Refl -> case actTyThinConsShift th ci2 sl2 a' of
                                Refl -> case actEThinConsShift th ci1 sl1 (EVar x) of
                                    Refl -> case actEThinConsShift th ci2 sl2 (EVar x) of
                                        Refl -> CHitRet ns1 ns2 hk1 hk2 de1 de2 eq12 sr
            CHitCoer eqL eqR eqLR ->
                case en' of
                    ECoer l' r' ->
                        case actTyThinConsShift th ci1 sl1 l' of
                            Refl -> case actTyThinConsShift th ci2 sl2 l' of
                                Refl -> case actTyThinConsShift th ci1 sl1 r' of
                                    Refl -> case actTyThinConsShift th ci2 sl2 r' of
                                        Refl -> CHitCoer eqL eqR eqLR

-- | Helper: thinning preserves 'EType'.
shiftEntryTypeThinLocal :: foreach (th :: Thin) (k :: Kind) -> shiftEntryThin th (EType k) :~: EType (shiftKindThin th k)
shiftEntryTypeThinLocal [] _ = Refl
shiftEntryTypeThinLocal (c : cs) k = shiftEntryTypeThinLocal cs (shiftKind c k)

-- | Helper: thinning preserves 'ETypeR'.
shiftEntryTypeRThinLocal :: foreach (th :: Thin) (a :: Ty) -> shiftEntryThin th (ETypeR a) :~: ETypeR (shiftTyThin th a)
shiftEntryTypeRThinLocal [] _ = Refl
shiftEntryTypeRThinLocal (c : cs) a = shiftEntryTypeRThinLocal cs (shiftTy c a)

-- | Helper: thinning preserves 'ECoerR'.
shiftEntryCoerRThinLocal :: foreach (th :: Thin) (a :: Ty) (b :: Ty) -> shiftEntryThin th (ECoerR a b) :~: ECoerR (shiftTyThin th a) (shiftTyThin th b)
shiftEntryCoerRThinLocal [] _ _ = Refl
shiftEntryCoerRThinLocal (c : cs) a b = shiftEntryCoerRThinLocal cs (shiftTy c a) (shiftTy c b)

-- | Helper: thinning preserves 'ESizeOrd'.
shiftEntrySizeOrdThinLocal :: foreach (th :: Thin) (p :: Ty) -> shiftEntryThin th (ESizeOrd p) :~: ESizeOrd (shiftTyThin th p)
shiftEntrySizeOrdThinLocal [] _ = Refl
shiftEntrySizeOrdThinLocal (c : cs) p = shiftEntrySizeOrdThinLocal cs (shiftTy c p)

-- | Helper: thinning preserves 'ESizeSub'.
shiftEntrySizeSubThinLocal :: foreach (th :: Thin) (a :: Ty) (b :: Ty) -> shiftEntryThin th (ESizeSub a b) :~: ESizeSub (shiftTyThin th a) (shiftTyThin th b)
shiftEntrySizeSubThinLocal [] _ _ = Refl
shiftEntrySizeSubThinLocal (c : cs) a b = shiftEntrySizeSubThinLocal cs (shiftTy c a) (shiftTy c b)

-- | Helper: 'actEntryThin' preserves 'EType'.
actEntryThinTypeLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (k :: Kind) -> actEntryThin th c sl (EType k) :~: EType (actKindThin th c sl k)
actEntryThinTypeLocal th c [] k = shiftEntryTypeThinLocal (liftThinN c th) k
actEntryThinTypeLocal th c (_ : rest) k = case actEntryThinTypeLocal th (Succ c) rest k of Refl -> Refl

-- | Helper: 'actEntryThin' preserves 'ETypeR'.
actEntryThinTypeRLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) -> actEntryThin th c sl (ETypeR a) :~: ETypeR (actTyThin th c sl a)
actEntryThinTypeRLocal th c [] a = shiftEntryTypeRThinLocal (liftThinN c th) a
actEntryThinTypeRLocal th c (_ : rest) a = case actEntryThinTypeRLocal th (Succ c) rest a of Refl -> Refl

-- | Helper: 'actEntryThin' preserves 'ECoerR'.
actEntryThinCoerRLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) (b :: Ty) -> actEntryThin th c sl (ECoerR a b) :~: ECoerR (actTyThin th c sl a) (actTyThin th c sl b)
actEntryThinCoerRLocal th c [] a b = shiftEntryCoerRThinLocal (liftThinN c th) a b
actEntryThinCoerRLocal th c (_ : rest) a b = case actEntryThinCoerRLocal th (Succ c) rest a b of Refl -> Refl

-- | Helper: 'actEntryThin' preserves 'ESizeOrd'.
actEntryThinSizeOrdLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (p :: Ty) -> actEntryThin th c sl (ESizeOrd p) :~: ESizeOrd (actTyThin th c sl p)
actEntryThinSizeOrdLocal th c [] p = shiftEntrySizeOrdThinLocal (liftThinN c th) p
actEntryThinSizeOrdLocal th c (_ : rest) p = case actEntryThinSizeOrdLocal th (Succ c) rest p of Refl -> Refl

-- | Helper: 'actEntryThin' preserves 'ESizeSub'.
actEntryThinSizeSubLocal :: foreach (th :: Thin) (c :: Nat) (sl :: List CloseItem) (a :: Ty) (b :: Ty) -> actEntryThin th c sl (ESizeSub a b) :~: ESizeSub (actTyThin th c sl a) (actTyThin th c sl b)
actEntryThinSizeSubLocal th c [] a b = shiftEntrySizeSubThinLocal (liftThinN c th) a b
actEntryThinSizeSubLocal th c (_ : rest) a b = case actEntryThinSizeSubLocal th (Succ c) rest a b of Refl -> Refl

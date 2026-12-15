{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns -Wunused-imports -Werror #-}

{- | Semantic equality on erased index terms for fragment F of function
extensionality.

See Note [Semantic index equality on closed index kinds].
-}
module DHCore.Dep.FunExt.IdxEq (
    -- * Closed index kinds of fragment F
    IdxKindF (..),
    idxKindShift,
    idxKindSubst,
    idxKindShiftNAt,
    idxKindActAt,

    -- * Semantic equality at closed index kinds
    IdxEq (..),
    idxEqKind,
    idxEqRefl,
    idxEqSym,
    idxEqTrans,
    idxEqOfJoin,
    groundDeclUnique,

    -- * Constructor congruence and apartness refutations
    AllObservationsList (..),
    allObsConCong,
    allObsRefutesDiffCon,
    joinNomRefutesDiffCon,
    joinNomRefutesDiffMatch,
) where

import DHCore.Arith (Neq (..), neqIrrefl)
import DHCore.Dep.Erase (eraseE (..))
import DHCore.Dep.FunExt.ClosedErase (CloseItem, actKindAt (..), closeItemRepl, shiftKindNAt (..))
import DHCore.Dep.FunExt.GroundArrow (GroundArrowObservations, GroundDecl (..))
import DHCore.Dep.FunExt.Observation (
    ConstructorMatch (..),
    ConstructorObservation (..),
    observeJoin,
    observeRefl,
    observeSym,
    observeTrans,
 )
import DHCore.Dep.FunExt.Tree (AllObservations)
import DHCore.Dep.Par (
    ConJoinNom (..),
    FromConNom (..),
    JoinNom,
    ParNomStar,
    StarArgsNom,
    conJoinNom,
    fromConNom,
    joinNomApp,
    joinNomRefl,
    joinNomSym,
    joinNomTrans,
    starArgsNomTarget,
 )
import DHCore.Dep.Sig (Is (..), Sig, lookupUnique)
import DHCore.Dep.Syntax (
    Expr (..),
    KVal,
    Kind (..),
    MatchFlag (..),
    Repl,
    TermMode (ModeL),
    Ty (..),
    TypeHeadLifted,
    shiftKind (..),
    shiftReplN (..),
    substKind (..),
 )
import DHCore.Dep.Untyped (U (..))
import Data.Kind (Type)
import Data.List.Dependent.All (All2 (..), all2Sym, all2Trans)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (Join (..), Star (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)
import GHC.List (List)

{- Note [Semantic index equality on closed index kinds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The semantic consistency model defines index equality on erased terms with no
typing premise:

  * At a closed ground datatype @D@ in @{Bool, Nat, Empty}@, 'IdxEq' is
    'AllObservations' (constructor agreement at every finite depth).
  * At a closed logical arrow @D1 ->L D2@, 'IdxEq' is 'GroundArrowObservations'
    (pointwise 'AllObservations' at every canonical 'GroundValue' of @D1@).
  * At @TMatchability@ and @TMultiplicity@, 'IdxEq' is nominal joinability
    'JoinNom', which is an equivalence, contains 'J', and refutes distinct
    matchability tags via 'conJoinNom'.

Each 'IdxKindF' is closed, so shifting and substitution act as the identity on
its kind ('idxKindShift', 'idxKindSubst'). This module imports no consistency
lemmas.
-}

--------------------------------------------------------------------------------
-- Part 1: Closed index kinds of fragment F
--------------------------------------------------------------------------------

-- | Witness that @k@ is a closed index kind of fragment F.
type IdxKindF :: Sig -> Kind -> Type
data IdxKindF sig k where
    IKFData :: GroundDecl sig datatype d -> IdxKindF sig (KVal (TCon d))
    IKFFun ::
        GroundDecl sig dom d1 ->
        GroundDecl sig cod d2 ->
        IdxKindF sig (KVal (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon d1) (TCon d2)))
    IKFMatch :: IdxKindF sig (KVal TMatchability)
    IKFMult :: IdxKindF sig (KVal TMultiplicity)

-- | Shifting leaves every closed index kind of fragment F unchanged.
idxKindShift :: foreach (c :: Nat) -> IdxKindF sig k -> shiftKind c k :~: k
idxKindShift _ (IKFData _) = Refl
idxKindShift _ (IKFFun _ _) = Refl
idxKindShift _ IKFMatch = Refl
idxKindShift _ IKFMult = Refl

-- | Substituting leaves every closed index kind of fragment F unchanged.
idxKindSubst :: foreach (c :: Nat) (s :: Repl) -> IdxKindF sig k -> substKind c s k :~: k
idxKindSubst _ _ (IKFData _) = Refl
idxKindSubst _ _ (IKFFun _ _) = Refl
idxKindSubst _ _ IKFMatch = Refl
idxKindSubst _ _ IKFMult = Refl

-- | Iterated shifting leaves every closed index kind of fragment F unchanged.
idxKindShiftNAt :: foreach (c :: Nat) (n :: Nat) -> IdxKindF sig k -> shiftKindNAt c n k :~: k
idxKindShiftNAt _ Zero _ = Refl
idxKindShiftNAt c (Succ n) ik = case idxKindShiftNAt c n ik of
    Refl -> idxKindShift c ik

-- | Any closing substitution leaves every closed index kind of fragment F unchanged.
idxKindActAt :: foreach (n :: Nat) (c :: Nat) (sl :: List CloseItem) -> IdxKindF sig k -> actKindAt n c sl k :~: k
idxKindActAt n c [] ik = idxKindShiftNAt c n ik
idxKindActAt n c (item : rest) ik = case idxKindActAt n (Succ c) rest ik of
    Refl -> idxKindSubst c (shiftReplN c (closeItemRepl item)) ik

--------------------------------------------------------------------------------
-- Part 2: Semantic equality at closed index kinds
--------------------------------------------------------------------------------

-- | Semantic equality @u1 ≈_k u2@ on erased index terms with no typing premise.
type IdxEq :: Sig -> Kind -> U -> U -> Type
data IdxEq sig k u1 u2 where
    IEData :: GroundDecl sig datatype d -> AllObservations sig u1 u2 -> IdxEq sig (KVal (TCon d)) u1 u2
    IEFun ::
        GroundDecl sig dom d1 ->
        GroundDecl sig cod d2 ->
        GroundArrowObservations sig dom d1 u1 u2 ->
        IdxEq sig (KVal (TArr ModeL (TTm (EMatch Unmatchable)) TMultMany TypeHeadLifted TypeHeadLifted (TCon d1) (TCon d2))) u1 u2
    IEMatch :: JoinNom sig u1 u2 -> IdxEq sig (KVal TMatchability) u1 u2
    IEMult :: JoinNom sig u1 u2 -> IdxEq sig (KVal TMultiplicity) u1 u2

-- | Recover the closed index kind witness carried by 'IdxEq'.
idxEqKind :: IdxEq sig k u1 u2 -> IdxKindF sig k
idxEqKind (IEData decl _) = IKFData decl
idxEqKind (IEFun d1 d2 _) = IKFFun d1 d2
idxEqKind (IEMatch _) = IKFMatch
idxEqKind (IEMult _) = IKFMult

-- | Reflexivity of semantic index equality on all erased terms.
idxEqRefl :: foreach (sig :: Sig) (u :: U) -> IdxKindF sig k -> IdxEq sig k u u
idxEqRefl _ _ (IKFData decl) = IEData decl (\depth -> observeRefl depth)
idxEqRefl _ _ (IKFFun d1 d2) = IEFun d1 d2 (\_ _ depth -> observeRefl depth)
idxEqRefl _ _ IKFMatch = IEMatch joinNomRefl
idxEqRefl _ _ IKFMult = IEMult joinNomRefl

-- | Symmetry of semantic index equality.
idxEqSym :: IdxEq sig k u1 u2 -> IdxEq sig k u2 u1
idxEqSym (IEData decl obs) = IEData decl (\depth -> observeSym (obs depth))
idxEqSym (IEFun d1 d2 obs) = IEFun d1 d2 (\arg val depth -> observeSym (obs arg val depth))
idxEqSym (IEMatch j) = IEMatch (joinNomSym j)
idxEqSym (IEMult j) = IEMult (joinNomSym j)

-- | Two declarations at the same signature index classify the same ground datatype.
groundDeclUnique :: GroundDecl sig dom1 d -> GroundDecl sig dom2 d -> dom1 :~: dom2
groundDeclUnique (GroundNatDecl l1) (GroundNatDecl l2) = case lookupUnique l1 l2 of Refl -> Refl
groundDeclUnique (GroundNatDecl l1) (GroundBoolDecl l2) = case lookupUnique l1 l2 of {}
groundDeclUnique (GroundNatDecl l1) (GroundEmptyDecl l2) = case lookupUnique l1 l2 of {}
groundDeclUnique (GroundBoolDecl l1) (GroundNatDecl l2) = case lookupUnique l1 l2 of {}
groundDeclUnique (GroundBoolDecl l1) (GroundBoolDecl l2) = case lookupUnique l1 l2 of Refl -> Refl
groundDeclUnique (GroundBoolDecl l1) (GroundEmptyDecl l2) = case lookupUnique l1 l2 of {}
groundDeclUnique (GroundEmptyDecl l1) (GroundNatDecl l2) = case lookupUnique l1 l2 of {}
groundDeclUnique (GroundEmptyDecl l1) (GroundBoolDecl l2) = case lookupUnique l1 l2 of {}
groundDeclUnique (GroundEmptyDecl l1) (GroundEmptyDecl l2) = case lookupUnique l1 l2 of Refl -> Refl

-- | Transitivity of semantic index equality.
idxEqTrans :: foreach (sig :: Sig) (u2 :: U) -> IdxEq sig k u1 u2 -> IdxEq sig k u2 u3 -> IdxEq sig k u1 u3
idxEqTrans _ _ (IEData decl obs1) (IEData _ obs2) = IEData decl (\depth -> observeTrans depth (obs1 depth) (obs2 depth))
idxEqTrans _ _ (IEFun d1 c1 obs1) (IEFun d2 _ obs2) = case groundDeclUnique d1 d2 of
    Refl -> IEFun d1 c1 (\arg val depth -> observeTrans depth (obs1 arg val depth) (obs2 arg val depth))
idxEqTrans sig u2 (IEMatch j1) (IEMatch j2) = IEMatch (joinNomTrans sig u2 j1 j2)
idxEqTrans sig u2 (IEMult j1) (IEMult j2) = IEMult (joinNomTrans sig u2 j1 j2)

-- | Nominal joinability implies semantic index equality at every fragment-F kind.
idxEqOfJoin :: foreach (sig :: Sig) (u1 :: U) (u2 :: U) -> IdxKindF sig k -> JoinNom sig u1 u2 -> IdxEq sig k u1 u2
idxEqOfJoin sig u1 u2 (IKFData decl) j = IEData decl (\depth -> observeJoin sig depth u1 u2 j)
idxEqOfJoin sig u1 u2 (IKFFun d1 d2) j =
    IEFun d1 d2 (\arg _ depth -> observeJoin sig depth (UApp u1 (eraseE arg)) (UApp u2 (eraseE arg)) (joinNomApp u1 u2 (eraseE arg) (eraseE arg) j joinNomRefl))
idxEqOfJoin _ _ _ IKFMatch j = IEMatch j
idxEqOfJoin _ _ _ IKFMult j = IEMult j

--------------------------------------------------------------------------------
-- Part 3: Constructor congruence and apartness refutations
--------------------------------------------------------------------------------

-- | Lift a field-wise multi-step reduction to depth-bounded observations.
observeStarArgs ::
    foreach (sig :: Sig) (depth :: Nat) (as :: List U) (bs :: List U) ->
    StarArgsNom sig as bs ->
    All2 (ConstructorObservation sig depth) as bs
observeStarArgs _ _ [] [] ANil2 = ANil2
observeStarArgs sig depth (a : as) (b : bs) (ACons2 step steps) =
    ACons2 (observeJoin sig depth a b (MkJoin step StarRefl)) (observeStarArgs sig depth as bs steps)

-- | Pointwise all-depth constructor agreement across two argument lists.
type AllObservationsList :: Sig -> List U -> List U -> Type
data AllObservationsList sig as bs where
    AOLNil :: AllObservationsList sig [] []
    AOLCons :: AllObservations sig a b -> AllObservationsList sig as bs -> AllObservationsList sig (a : as) (b : bs)

-- | Extract pointwise observations at one depth from 'AllObservationsList'.
allObsAtDepth :: foreach (depth :: Nat) -> AllObservationsList sig as bs -> All2 (ConstructorObservation sig depth) as bs
allObsAtDepth _ AOLNil = ANil2
allObsAtDepth depth (AOLCons obs rest) = ACons2 (obs depth) (allObsAtDepth depth rest)

-- | One direction of constructor congruence at depth @Succ depth@.
matchConCong ::
    foreach (sig :: Sig) (depth :: Nat) (d :: Nat) (i :: Nat) (as :: List U) (bs :: List U) ->
    All2 (ConstructorObservation sig depth) as bs ->
    foreach (d' :: Nat) (i' :: Nat) (as' :: List U) ->
    ParNomStar sig (UCon d i as) (UCon d' i' as') ->
    ConstructorMatch sig depth d' i' as' (UCon d i bs)
matchConCong sig depth _ _ as bs fieldObs _ _ _ trace =
    case fromConNom as trace of
        FromConNom argSteps -> case starArgsNomTarget as argSteps of
            Is as' ->
                let fromAs' = all2Sym (\obs -> observeSym obs) (observeStarArgs sig depth as as' argSteps)
                 in MatchConstructor bs StarRefl (all2Trans (\l r -> observeTrans depth l r) fromAs' fieldObs)

-- | Constructor congruence for 'AllObservations' (supports 'CPro').
allObsConCong ::
    foreach (sig :: Sig) (d :: Nat) (i :: Nat) (as :: List U) (bs :: List U) ->
    AllObservationsList sig as bs ->
    AllObservations sig (UCon d i as) (UCon d i bs)
allObsConCong _ _ _ _ _ _ Zero = ObserveZero
allObsConCong sig d i as bs fieldObs (Succ depth) =
    let atD = allObsAtDepth depth fieldObs
        atDSym = all2Sym (\obs -> observeSym obs) atD
     in ObserveSucc
            (\d' i' as' trace -> matchConCong sig depth d i as bs atD d' i' as' trace)
            (\d' i' bs' trace -> matchConCong sig depth d i bs as atDSym d' i' bs' trace)

-- | Two constructors with distinct tags cannot agree on all observations (refutes 'ApartPro').
allObsRefutesDiffCon ::
    foreach (d1 :: Nat) (i1 :: Nat) (as :: List U) (bs :: List U) ->
    AllObservations sig (UCon d1 i1 as) (UCon d2 i2 bs) ->
    Neq i1 i2 ->
    Void
allObsRefutesDiffCon d1 i1 as bs obs neq =
    case obs (Succ Zero) of
        ObserveSucc forward _ -> case forward d1 i1 as StarRefl of
            MatchConstructor _ trace _ -> case fromConNom bs trace of
                FromConNom _ -> neqIrrefl neq

-- | Distinct constructor tags are not nominally joinable.
joinNomRefutesDiffCon ::
    foreach (as :: List U) (bs :: List U) ->
    JoinNom sig (UCon d1 i1 as) (UCon d2 i2 bs) ->
    Neq i1 i2 ->
    Void
joinNomRefutesDiffCon as bs j neq =
    case conJoinNom as bs j of
        ConJoinNom _ -> neqIrrefl neq

-- | Distinct matchability tags are not nominally joinable (refutes 'ApartMatch').
joinNomRefutesDiffMatch ::
    JoinNom sig (UCon Zero i1 []) (UCon Zero i2 []) ->
    Neq i1 i2 ->
    Void
joinNomRefutesDiffMatch j neq = joinNomRefutesDiffCon [] [] j neq

{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Strengthened Pass C1 erasure soundness (Slice 13b-5): proves that Pass C1
never produces 'C1Mismatch' by fusing the Pass C1 transformation with the
binary fundamental lemma ('passC1FundE', 'passC1FundE1'), eliminates both
'C1Mismatch' and 'FixPoint' unconditionally on fix-free derivations
('passC1FundEFixFree', 'eraseSoundPassC1FixFree'), and proves Pass C1
observation soundness for open derivations instantiated with any closing
related substitution ('openEraseSoundPassC1FixFree').

See Note [Eliminating C1Mismatch for Pass C1].
-}
module DHCore.Dep.Logical.Open.ErasePassC1 (
    -- * Decidable fix-point freedom predicate
    andBool (..),
    andBoolL,
    andBoolR,
    hasNoFix (..),
    hasNoFixList (..),
    FixFree,
    FixFreeList,
    checkFixFree,

    -- * Zero-mismatch Pass C1 fundamental lemma (Level 0 and Level 1)
    PassC1Fund0 (..),
    PassC1Fund1 (..),
    PassC1Alts (..),
    PassC1AltsR (..),
    PassC1Slots (..),
    PassC1Lits (..),
    PassC1Lits1 (..),
    passC1FundE,
    passC1FundE1,

    -- * Unconditional fix-free Pass C1 fundamental lemma
    PassC1Fund0Ok (..),
    PassC1Fund1Ok (..),
    PassC1AltsOk (..),
    PassC1AltsROk (..),
    PassC1SlotsOk (..),
    PassC1LitsOk (..),
    PassC1Lits1Ok (..),
    passC1FundEFixFree,
    passC1FundE1FixFree,

    -- * Strengthened closed and open Pass C1 erasure soundness
    observeBinaryRel,
    PassC1Obs (..),
    PassC1ObsOk (..),
    OpenPassC1ObsOk (..),
    eraseSoundPassC1,
    eraseSoundPassC1FixFree,
    openEraseSoundPassC1FixFree,
) where

import DHCore.Dep.Context
import DHCore.Dep.EraseThm (RStepsTo, RTerm (..), eraseSteps, eraseTerm (..), rApplyOrd (..))
import DHCore.Dep.EraseThm.RuntimePSubst (psubstR (..), psubstRNil)
import DHCore.Dep.EraseThm.Step (CastOperand (..), nominalOperand, representationalOperand)
import DHCore.Dep.Logical.NbE (SubList (..), isLevel)
import DHCore.Dep.Logical.Open.EraseRel (
    InterpFieldsE (..),
    InterpPosE (..),
    MuDataE (..),
    PEList (..),
    PredEqE (..),
    ProofErased (..),
    RelE0,
    RelE0List,
    RelMatch (..),
    RelPrim (..),
    SrcVal (..),
    atRelE0List,
 )
import DHCore.Dep.Logical.Open.EraseSound (
    FOCons (..),
    FOPos (..),
    FOPosList (..),
    FirstOrder (..),
    Obs (..),
    ObservedListR (..),
    ObservedR (..),
    RObs (..),
    RObsList (..),
    SObs (..),
    SObsList (..),
 )
import DHCore.Dep.Logical.Open.FundEraseAlt (AltsE (..), AltsRE (..), fundCaseE, fundCaseProofE, fundCaseRE, noFieldSlots)
import DHCore.Dep.Logical.Open.FundEraseBase (FundE (..), FundE1 (..), RelSub (..), relSubToSubOk)
import DHCore.Dep.Logical.Open.FundEraseCase (
    LitE (..),
    LitE1 (..),
    fundCaseLitE,
    fundCaseLitE1,
    fundCaseMatchE,
    fundCaseMatchE1,
    fundLetE,
    fundLetE1,
 )
import DHCore.Dep.Logical.Open.FundEraseData (SlotsE (..), fundConE)
import DHCore.Dep.Logical.Open.FundEraseL1 (
    fund0To1E,
    fundAppE1,
    fundAppRE1,
    fundCoAppE1,
    fundCoAppRE1,
    fundCoLamE1,
    fundCoLamRE1,
    fundLamE1,
    fundLamRE1,
    fundTAppIdxE1,
    fundTAppTypeE1,
    fundTLamIdxE1,
    fundTLamTypeE1,
    fundVarE1,
 )
import DHCore.Dep.Logical.Open.FundEraseTerm
import DHCore.Dep.Logical.Open.Relation (ConValO (..))
import DHCore.Dep.Logical.Open.Steps (ncsToSteps, preserveSteps)
import DHCore.Dep.Logical.Positivity (LogicalSig)
import DHCore.Dep.Logical.Skeleton (skel0 (..))
import DHCore.Dep.Logical.SubAction (actEAt (..), actTyAt (..))
import DHCore.Dep.Logical.SubstCompose (hasTypeSubstList)
import DHCore.Dep.Logical.Typing (
    Level (..),
    LogicalAltsOk (..),
    LogicalAltsROk (..),
    LogicalHasType (..),
    LogicalKind (..),
    LogicalLitBranches (..),
    LogicalRuntimeTypeH (..),
    LogicalSlotsOk (..),
    logicalKArgsToKArgs,
    logicalToHasType,
 )
import DHCore.Dep.Roles (LeastRoles (..))
import DHCore.Dep.Sig
import DHCore.Dep.Syntax hiding (RCoApp, shiftEN)
import DHCore.Dep.Typing
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Relation.Rewriting.Dependent (starTrans)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Unit)

{- Note [Eliminating C1Mismatch for Pass C1]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In "DHCore.Dep.Logical.Open.EraseSound", 'eraseProofCasesL' checks at each
single-alternative 'LTyCase' node whether the single constructor has
'noFieldSlots', and discards the 'NoFieldSlots' witness when returning
'SomePE'. "DHCore.Dep.Logical.Open.FundErase" then re-checks 'noFieldSlots'
and 'decEqSlotTags ord (slotOrder slots)', yielding 'Either NoResult' with
constructors 'C1Mismatch' and 'FixPoint'.

See Note [Erasure soundness] in "DHCore.Dep.Logical.Open.EraseSound":
"A lemma that the pass never gives C1Mismatch would remove that check; it is
a later strengthening."

This module delivers that strengthening without modifying existing modules:

1. 'passC1FundE' and 'passC1FundE1' run the exact Pass C1 erasure rule of
   'eraseProofCasesL' fused with the binary fundamental lemma, retaining the
   'NoFieldSlots' witness directly at every 'PECaseProof' node. Their return
   types ('PassC1Fund0', 'PassC1Fund1') have NO 'C1Mismatch' case: only
   'Left ()' for a fixed point ('LTyFixNat', 'LTyFixNatR', 'LTyFixData') or
   'Right (FundE ...)'.
2. On any fix-free expression ('FixFree e', decidable via 'checkFixFree'),
   'passC1FundEFixFree' and 'passC1FundE1FixFree' return 'FundE' and 'FundE1'
   unconditionally (no 'Either' at all).
3. 'eraseSoundPassC1' removes 'C1Mismatch' from closed Pass C1 soundness,
   'eraseSoundPassC1FixFree' gives unconditional 'ObservedR' for closed
   fix-free terms, and 'openEraseSoundPassC1FixFree' erases an open fix-free
   logical derivation once and proves first-order observation agreement under
   any closing 'RelSub'.
-}

-- ---------------------------------------------------------------------------
-- 1. Decidable fix-point freedom predicate
-- ---------------------------------------------------------------------------

-- | Total Boolean conjunction for promoted expressions.
andBool :: Bool -> Bool -> Bool
andBool True True = True
andBool True False = False
andBool False _ = False

-- | Project the left conjunct from @andBool a b == True@.
andBoolL :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> a :~: True
andBoolL True _ Refl = Refl

-- | Project the right conjunct from @andBool a b == True@.
andBoolR :: foreach (a :: Bool) (b :: Bool) -> andBool a b :~: True -> b :~: True
andBoolR True True Refl = Refl

-- | Check whether an expression contains no 'EFix' node.
hasNoFix :: Expr -> Bool
hasNoFix (EVar _) = True
hasNoFix (EMatch _) = True
hasNoFix EMultOne = True
hasNoFix EMultMany = True
hasNoFix (EMultMul p q) = andBool (hasNoFix p) (hasNoFix q)
hasNoFix ESize0 = True
hasNoFix (ESizeUp i) = hasNoFix i
hasNoFix (ESizeMax i j) = andBool (hasNoFix i) (hasNoFix j)
hasNoFix (ESizeFin i) = hasNoFix i
hasNoFix ESizeInfty = True
hasNoFix (ELam _ _ _ b) = hasNoFix b
hasNoFix (ELamR _ _ _ _ b) = hasNoFix b
hasNoFix (EIntAdd _ a b) = andBool (hasNoFix a) (hasNoFix b)
hasNoFix (EPrimOp1 _ _ a) = hasNoFix a
hasNoFix (EPrimOp2 _ _ a b) = andBool (hasNoFix a) (hasNoFix b)
hasNoFix (EUTuple _ _ es) = hasNoFixList es
hasNoFix (ECaseUTuple e _ arm) = andBool (hasNoFix e) (hasNoFix arm)
hasNoFix (EUSum _ _ _ e) = hasNoFix e
hasNoFix (ECaseUSum e _ arms) = andBool (hasNoFix e) (hasNoFixList arms)
hasNoFix (ESolo e) = hasNoFix e
hasNoFix (ECaseSolo e b) = andBool (hasNoFix e) (hasNoFix b)
hasNoFix (EApp f u) = andBool (hasNoFix f) (hasNoFix u)
hasNoFix (ETLam _ _ b) = hasNoFix b
hasNoFix (ETApp f _) = hasNoFix f
hasNoFix (ECoLam _ _ b) = hasNoFix b
hasNoFix (ECoLamR _ _ b) = hasNoFix b
hasNoFix (EPack _ _ e) = hasNoFix e
hasNoFix (EUnpackPack _ _ _ e b) = andBool (hasNoFix e) (hasNoFix b)
hasNoFix (EUnpackCase _ e _ alts) = andBool (hasNoFix e) (hasNoFixList alts)
hasNoFix (EUnpackNested _ e _ alts) = andBool (hasNoFix e) (hasNoFixList alts)
hasNoFix (EUnpack _ _ e _ b) = andBool (hasNoFix e) (hasNoFix b)
hasNoFix (EPrivateField _ e b) = andBool (hasNoFix e) (hasNoFix b)
hasNoFix (EObservedCase _ e b _ alts) = andBool (andBool (hasNoFix e) (hasNoFix b)) (hasNoFixList alts)
hasNoFix (EObservedField _ e b) = andBool (hasNoFix e) (hasNoFix b)
hasNoFix (ECoApp f _) = hasNoFix f
hasNoFix (ECoAppR f _) = hasNoFix f
hasNoFix (ECast e _) = hasNoFix e
hasNoFix (ECastR e _) = hasNoFix e
hasNoFix (ESubMult e _) = hasNoFix e
hasNoFix (ESizeOrdLam _ b) = hasNoFix b
hasNoFix (ESizeSubLam _ _ b) = hasNoFix b
hasNoFix (ESizeOrdApp f _) = hasNoFix f
hasNoFix (ESizeSubApp f _) = hasNoFix f
hasNoFix (EDelay _ _ _ b) = hasNoFix b
hasNoFix (EForce _ _ e) = hasNoFix e
hasNoFix (ECoerceSize e _) = hasNoFix e
hasNoFix (ECloseCo _ b) = hasNoFix b
hasNoFix (ECon _ _ _ _ _ _ es) = hasNoFixList es
hasNoFix (ECase _ e _ alts) = andBool (hasNoFix e) (hasNoFixList alts)
hasNoFix (ECaseMatch e _ m u) = andBool (hasNoFix e) (andBool (hasNoFix m) (hasNoFix u))
hasNoFix (ECaseR _ _ e _ _ alts) = andBool (hasNoFix e) (hasNoFixList alts)
hasNoFix (ECaseLit e _ _ arms def) = andBool (hasNoFix e) (andBool (hasNoFixList arms) (hasNoFix def))
hasNoFix (ELet _ _ e b) = andBool (hasNoFix e) (hasNoFix b)
hasNoFix (EFix _ _) = False
hasNoFix (ELit _) = True
hasNoFix (ETy _) = True
hasNoFix (EAbsurd _ _) = True

-- | 'hasNoFix' on a list of expressions.
hasNoFixList :: List Expr -> Bool
hasNoFixList [] = True
hasNoFixList (e : es) = andBool (hasNoFix e) (hasNoFixList es)

-- | Proposition that an expression contains no fixed point.
type FixFree :: Expr -> Type
type FixFree e = hasNoFix e :~: True

-- | Proposition that a list of expressions contains no fixed point.
type FixFreeList :: List Expr -> Type
type FixFreeList es = hasNoFixList es :~: True

-- | Decide 'FixFree' on any expression.
checkFixFree :: foreach (e :: Expr) -> Maybe (FixFree e)
checkFixFree e = case hasNoFix e of
    True -> Just Refl
    False -> Nothing

-- ---------------------------------------------------------------------------
-- 3. Zero-mismatch Pass C1 fundamental lemma (arbitrary logical derivations)
-- ---------------------------------------------------------------------------

-- | Output of Pass C1 at Level 0: no 'C1Mismatch' case exists.
type PassC1Fund0 :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> Type
data PassC1Fund0 sig rt g e a where
    PassC1Fund0 ::
        forall sig rt g e a r.
        Is r ->
        ProofErased sig e r ->
        Either Unit (FundE sig rt g e a r) ->
        PassC1Fund0 sig rt g e a

-- | Output of Pass C1 at Level 1: no 'C1Mismatch' case exists.
type PassC1Fund1 :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> Type
data PassC1Fund1 sig rt g e a where
    PassC1Fund1 ::
        forall sig rt g e a r.
        Is r ->
        ProofErased sig e r ->
        Either Unit (FundE1 sig rt g e a r) ->
        PassC1Fund1 sig rt g e a

-- | Pass C1 output for 'LogicalAltsOk'.
type PassC1Alts :: Sig -> RoleTable -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> Type
data PassC1Alts sig rt g q alts cs ts hr r where
    PassC1Alts ::
        forall sig rt g q alts cs ts hr r ralts.
        Is ralts ->
        PEList sig alts ralts ->
        Either Unit (AltsE sig rt g q alts cs ts hr r ralts) ->
        PassC1Alts sig rt g q alts cs ts hr r

-- | Pass C1 output for 'LogicalAltsROk'.
type PassC1AltsR :: Sig -> RoleTable -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data PassC1AltsR sig rt g q alts cs ts i d j r where
    PassC1AltsR ::
        forall sig rt g q alts cs ts i d j r ralts.
        Is ralts ->
        PEList sig alts ralts ->
        Either Unit (AltsRE sig rt g q alts cs ts i d j r ralts) ->
        PassC1AltsR sig rt g q alts cs ts i d j r

-- | Pass C1 output for 'LogicalSlotsOk'.
type PassC1Slots :: Sig -> RoleTable -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data PassC1Slots sig rt g slots xs kos es env where
    PassC1Slots ::
        forall sig rt g slots xs kos es env rs.
        Is rs ->
        PEList sig es rs ->
        Either Unit (SlotsE sig rt g slots xs kos es env rs) ->
        PassC1Slots sig rt g slots xs kos es env

-- | Pass C1 output for 'LogicalLitBranches' at Level 0.
type PassC1Lits :: Sig -> RoleTable -> List Entry -> List PrimLit -> List Expr -> Ty -> Type
data PassC1Lits sig rt g ks arms t where
    PassC1Lits ::
        forall sig rt g ks arms t rarms.
        Is rarms ->
        PEList sig arms rarms ->
        Either Unit (LitE sig rt g ks arms t rarms) ->
        PassC1Lits sig rt g ks arms t

-- | Pass C1 output for 'LogicalLitBranches' at Level 1.
type PassC1Lits1 :: Sig -> RoleTable -> List Entry -> List PrimLit -> List Expr -> Ty -> Type
data PassC1Lits1 sig rt g ks arms t where
    PassC1Lits1 ::
        forall sig rt g ks arms t rarms.
        Is rarms ->
        PEList sig arms rarms ->
        Either Unit (LitE1 sig rt g ks arms t rarms) ->
        PassC1Lits1 sig rt g ks arms t

runtimeHeadH :: LogicalRuntimeTypeH sig g lvl hr r -> Is hr
runtimeHeadH (LLiftedResultH _) = Is (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))
runtimeHeadH (LPrimitiveResultH (Is p)) = Is (TTypeHead SortType (primRepTy p))

-- | Fused Pass C1 erasure and Level 0 binary fundamental lemma with zero 'C1Mismatch'.
passC1FundE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) ->
    LogicalHasType sig g L0 e a ->
    PassC1Fund0 sig rt g e a
passC1FundE sig rt _ _ (MkLeastRoles rsig _) g (EVar x) a (LTyVar l lrt) =
    PassC1Fund0 (Is (RVar x)) PEVar (Right (FundE (\sl _ rs -> fundVarE sig rt rsig g sl x a rs l lrt)))
passC1FundE _ _ _ _ _ g (EVar x) _ (LTyVarR l _) =
    PassC1Fund0 (Is (RVar x)) PEVar (Right (FundE (\sl _ rs -> fundVarRE g sl x rs l)))
passC1FundE _ _ _ _ _ g (EVar x) _ (LTyVarTR l _) =
    PassC1Fund0 (Is (RVar x)) PEVar (Right (FundE (\sl _ rs -> fundVarTRE g sl x rs l)))
passC1FundE _ _ _ _ _ _ (EMatch m) _ LTyMatch =
    PassC1Fund0 (Is (RCon Zero (matchFlagTag m) [] [])) PEMatch (Right (FundE (\sl _ rs -> fundMatchE sl m rs)))
passC1FundE _ _ _ _ _ _ EMultOne _ LTyMultOne =
    PassC1Fund0 (Is (RCon Zero (Succ (Succ Zero)) [] [])) PEMultOne (Right (FundE (\sl _ rs -> fundMultOneE sl rs)))
passC1FundE _ _ _ _ _ _ EMultMany _ LTyMultMany =
    PassC1Fund0 (Is (RCon Zero (Succ (Succ (Succ Zero))) [] [])) PEMultMany (Right (FundE (\sl _ rs -> fundMultManyE sl rs)))
passC1FundE sig rt ws ls lr g (EMultMul p q) _ (LTyMultMul dp dq) =
    case passC1FundE sig rt ws ls lr g p TMultiplicity dp of
        PassC1Fund0 (Is rp) pp _ -> case passC1FundE sig rt ws ls lr g q TMultiplicity dq of
            PassC1Fund0 (Is rq) pq _ ->
                PassC1Fund0
                    (Is (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [rp, rq]))
                    (PEMultMul pp pq)
                    (Right (FundE (\sl _ rs -> fundMultMulE sl p q rp rq rs)))
passC1FundE _ _ _ _ _ _ (ELit l) _ LTyLit =
    PassC1Fund0 (Is (RLit l)) PELit (Right (FundE (\sl _ rs -> fundLitE sl l rs)))
passC1FundE sig rt ws _ lr g (EAbsurd t co) _ der@(LTyAbsurd _ _ _) =
    PassC1Fund0 (Is RAbsurd) PEAbsurd (Right (FundE (\sl _ rs -> fundAbsurdE sig rt ws lr g sl t co rs der)))
passC1FundE sig rt ws ls lr g (ELam tm mp a body) ty (LTyLam _ ka de fr _) =
    case ty of
        TArr _ _ _ _ h2 _ _ -> case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
            Is b -> case passC1FundE sig rt ws ls lr (ETerm a : g) body b de of
                PassC1Fund0 (Is rb) pb mb ->
                    PassC1Fund0
                        (Is (RLam rb))
                        (PELam pb)
                        ( case mb of
                            Left () -> Left ()
                            Right fb -> Right (FundE (\sl rl rs -> fundLamE sig rt g sl rl tm mp h2 a body b rb rs ka fr fb))
                        )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ELamR tm vis mp a body) _ (LTyLamR _ _ kb de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE sig rt ws ls lr (ERet a : g) body b de of
            PassC1Fund0 (Is rb) pb mb ->
                PassC1Fund0
                    (Is (RLam rb))
                    (PELamR pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE (\sl rl rs -> fundLamRE sig rt rsig g sl rl tm vis mp a body b rb rs kb fb))
                    )
passC1FundE sig rt ws ls lr g (EApp f u) b der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp h1 h2 a _) -> case passC1FundE sig rt ws ls lr g f (TArr tm mf mp h1 h2 a b) df of
            PassC1Fund0 (Is rf) pf mf' -> case passC1FundE sig rt ws ls lr g u a de of
                PassC1Fund0 (Is ru) pu mu' ->
                    PassC1Fund0
                        (Is (RApp rf ru))
                        (PEApp pf pu)
                        ( case mf' of
                            Left () -> Left ()
                            Right (FundE ff) -> case mu' of
                                Left () -> Left ()
                                Right (FundE fu) -> Right (FundE (\sl rl rs -> fundAppE sig rt ws g sl rl f u rf ru tm mf mp h1 h2 a b rs der (ff sl rl rs) (fu sl rl rs)))
                        )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (EApp f u) _ der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) -> case passC1FundE sig rt ws ls lr g f (TPi tm vis mp a b) df of
            PassC1Fund0 (Is rf) pf mf' -> case passC1FundE sig rt ws ls lr g u a de of
                PassC1Fund0 (Is ru) pu mu' ->
                    PassC1Fund0
                        (Is (RApp rf ru))
                        (PEApp pf pu)
                        ( case mf' of
                            Left () -> Left ()
                            Right (FundE ff) -> case mu' of
                                Left () -> Left ()
                                Right (FundE fu) -> Right (FundE (\sl rl rs -> fundAppRE sig rt ws rsig g sl rl f u rf ru tm vis mp a b rs der df (ff sl rl rs) (fu sl rl rs)))
                        )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ETLam tm k body) _ (LTyTLamIdx lwik kb de) = case k of
    KTy KClassSort _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy (KClassVal h) a -> case typeOfD sig (EType (KTy (KClassVal h) a) : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE sig rt ws ls lr (EType (KTy (KClassVal h) a) : g) body b de of
            PassC1Fund0 (Is rb) pb mb ->
                PassC1Fund0
                    (Is (RBox rb))
                    (PETLam pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE (\sl rl rs -> fundTLamIdxE sig rt rsig g sl rl tm h a body b rb rs kb fb))
                    )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ETApp f t) _ der@(LTyTAppIdx df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy (KClassVal h) a) b) -> case passC1FundE sig rt ws ls lr g f (TAll tm mf (KTy (KClassVal h) a) b) df of
            PassC1Fund0 (Is rf) pf mf' ->
                PassC1Fund0
                    (Is (RUnbox rf))
                    (PETApp pf)
                    ( case mf' of
                        Left () -> Left ()
                        Right (FundE ff) -> Right (FundE (\sl rl rs -> fundTAppIdxE sig rt ws rsig g sl f rf t tm mf h a b rs der df (ff sl rl rs)))
                    )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoLam t1 t2 body) (TCoArr k1 k2 _ _ _) (LTyCoLam _ _ _ _ kb de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE sig rt ws ls lr (ECoer t1 t2 : g) body b de of
            PassC1Fund0 (Is rb) pb mb ->
                PassC1Fund0
                    (Is (RCoLam rb))
                    (PECoLam pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE (\sl rl rs -> fundCoLamE @k1 @k2 sig rt rsig g sl rl t1 t2 body b rb rs kb fb))
                    )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoLamR t1 t2 body) _ (LTyCoLamR _ _ kb de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE sig rt ws ls lr (ECoerR t1 t2 : g) body b de of
            PassC1Fund0 (Is rb) pb mb ->
                PassC1Fund0
                    (Is (RCoLam rb))
                    (PECoLamR pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE (\sl rl rs -> fundCoLamRE sig rt rsig g sl rl t1 t2 body b rb rs kb fb))
                    )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoApp f co) _ der@(LTyCoApp df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr k1 k2 t1 t2 b) -> case passC1FundE sig rt ws ls lr g f (TCoArr k1 k2 t1 t2 b) df of
            PassC1Fund0 (Is rf) pf mf' ->
                PassC1Fund0
                    (Is (RCoApp rf))
                    (PECoApp pf)
                    ( case mf' of
                        Left () -> Left ()
                        Right (FundE ff) -> Right (FundE (\sl rl rs -> fundCoAppE @k1 @k2 sig rt ws rsig g sl f rf co t1 t2 b rs der df (ff sl rl rs)))
                    )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoAppR f rco) _ der@(LTyCoAppR df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case passC1FundE sig rt ws ls lr g f (TCoArrR t1 t2 b) df of
            PassC1Fund0 (Is rf) pf mf' ->
                PassC1Fund0
                    (Is (RCoApp rf))
                    (PECoAppR pf)
                    ( case mf' of
                        Left () -> Left ()
                        Right (FundE ff) -> Right (FundE (\sl rl rs -> fundCoAppRE sig rt ws rsig g sl f rf rco t1 t2 b rs der df (ff sl rl rs)))
                    )
passC1FundE sig rt ws ls lr g (ECast e0 co) a (LTyCastPrim de hco _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundE sig rt ws ls lr g e0 te de of
            PassC1Fund0 (Is r) pe me ->
                PassC1Fund0
                    (Is r)
                    (PECast pe)
                    ( case me of
                        Left () -> Left ()
                        Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastE sig rt ws ls lr g sl e0 r co te a rs de hco LKPrim (fe sl rl rs)))
                    )
passC1FundE sig rt ws ls lr g (ECast e0 co) a (LTyCast de hco kt2) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundE sig rt ws ls lr g e0 te de of
            PassC1Fund0 (Is r) pe me ->
                PassC1Fund0
                    (Is r)
                    (PECast pe)
                    ( case me of
                        Left () -> Left ()
                        Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastE sig rt ws ls lr g sl e0 r co te a rs de hco kt2 (fe sl rl rs)))
                    )
passC1FundE sig rt ws ls lr g (ECastR e0 rco) a (LTyCastRPrim de hrco _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundE sig rt ws ls lr g e0 te de of
            PassC1Fund0 (Is r) pe me ->
                PassC1Fund0
                    (Is r)
                    (PECastR pe)
                    ( case me of
                        Left () -> Left ()
                        Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastRE sig rt ws ls lr g sl e0 r rco te a rs de hrco LKPrim (fe sl rl rs)))
                    )
passC1FundE sig rt ws ls lr g (ECastR e0 rco) a (LTyCastR de hrco kt2) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundE sig rt ws ls lr g e0 te de of
            PassC1Fund0 (Is r) pe me ->
                PassC1Fund0
                    (Is r)
                    (PECastR pe)
                    ( case me of
                        Left () -> Left ()
                        Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCastRE sig rt ws ls lr g sl e0 r rco te a rs de hrco kt2 (fe sl rl rs)))
                    )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECon d j ts ord xs kos es) _ der@(LTyCon ld lcon lka slots) =
    case passC1SlotsE sig rt ws ls lr g es slots of
        PassC1Slots (Is rs0) pes ms ->
            PassC1Fund0
                (Is (RCon (Succ d) j ord rs0))
                (PECon pes)
                ( case ms of
                    Left () -> Left ()
                    Right sih -> Right (FundE (\sl rl rs -> fundConE sig rt ws ls rsig g sl rl d j ts xs kos es rs0 rs ld lcon lka der sih))
                )
passC1FundE sig rt ws ls lr g (ECaseMatch e0 r m u) _ (LTyCaseMatch de _ dm du) =
    case passC1FundE sig rt ws ls lr g e0 TMatchability de of
        PassC1Fund0 (Is re) pe me -> case passC1FundE sig rt ws ls lr g m r dm of
            PassC1Fund0 (Is rm) pm mm -> case passC1FundE sig rt ws ls lr g u r du of
                PassC1Fund0 (Is ru) pu mu ->
                    PassC1Fund0
                        (Is (RCase re [rm, ru]))
                        (PECaseMatch pe pm pu)
                        ( case me of
                            Left () -> Left ()
                            Right (FundE fe) -> case mm of
                                Left () -> Left ()
                                Right (FundE fm) -> case mu of
                                    Left () -> Left ()
                                    Right (FundE fu) -> Right (FundE (\sl rl rs -> fundCaseMatchE sig rt sl rl e0 r m u re rm ru (fe sl rl rs) (fm sl rl rs) (fu sl rl rs)))
                        )
passC1FundE sig rt ws ls lr g (ECaseLit e0 r ks arms def) _ (LTyCaseLit de _ _ lbs ddef) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TPrim p) -> case passC1FundE sig rt ws ls lr g e0 (TPrim p) de of
            PassC1Fund0 (Is re) pe me -> case passC1LitsE sig rt ws ls lr (ETerm (TPrim p) : g) arms lbs of
                PassC1Lits (Is rarms) parms ml -> case passC1FundE sig rt ws ls lr (ETerm (TPrim p) : g) def (shiftTy Zero r) ddef of
                    PassC1Fund0 (Is rdef) pdef md ->
                        PassC1Fund0
                            (Is (RCaseLit re ks rarms rdef))
                            (PECaseLit pe parms pdef)
                            ( case me of
                                Left () -> Left ()
                                Right (FundE fe) -> case ml of
                                    Left () -> Left ()
                                    Right lits -> case md of
                                        Left () -> Left ()
                                        Right fdef -> Right (FundE (\sl rl rs -> fundCaseLitE sig rt ws g sl rl p e0 r ks arms def re rarms rdef rs de (fe sl rl rs) lits fdef))
                            )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECase q e0 r alts) _ (LTyCase _ de ld lka hrW lalts) =
    case runtimeHeadH hrW of
        Is hr -> case conPartsKArgs ld (typeOfD sig g e0 (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
            Is2 d ts -> case passC1FundE sig rt ws ls lr g e0 (tConApp d ts) de of
                PassC1Fund0 (Is re) pe me -> case lalts of
                    LAltsNil ->
                        PassC1Fund0
                            (Is (RCase re []))
                            (PECase pe PENil)
                            ( case me of
                                Left () -> Left ()
                                Right (FundE fe) -> Right (FundE (\sl rl rs -> fundCaseE sig rt ws ls rsig g sl rl q e0 hr r [] [] d ts re rs de ld lka (fe sl rl rs) AENil))
                            )
                    LAltsCons sm da LAltsNil -> case alts of
                        [alt] -> case typeOfD sig g alt (logicalToHasType sig da) of
                            Is ta -> case passC1FundE sig rt ws ls lr g alt ta da of
                                PassC1Fund0 (Is ra) pa ma -> case lookupVal sig ld of
                                    Is (MkDecl _ [MkCon slots]) -> case noFieldSlots slots of
                                        Just nf ->
                                            PassC1Fund0
                                                (Is (rApplyOrd (slotOrder slots) ra []))
                                                (PECaseProof (slotOrder slots) pe pa)
                                                ( case me of
                                                    Left () -> Left ()
                                                    Right (FundE fp) -> case ma of
                                                        Left () -> Left ()
                                                        Right fa ->
                                                            Right
                                                                ( FundE
                                                                    ( \sl rl rs ->
                                                                        fundCaseProofE sig rt ws ls rsig g sl rl q e0 hr r alt ra slots d ts re rs de ld lka nf (fp sl rl rs) (AECons sm da fa AENil)
                                                                    )
                                                                )
                                                )
                                        Nothing ->
                                            PassC1Fund0
                                                (Is (RCase re [ra]))
                                                (PECase pe (PECons pa PENil))
                                                ( case me of
                                                    Left () -> Left ()
                                                    Right (FundE fe) -> case ma of
                                                        Left () -> Left ()
                                                        Right fa ->
                                                            Right
                                                                ( FundE
                                                                    ( \sl rl rs ->
                                                                        fundCaseE sig rt ws ls rsig g sl rl q e0 hr r [alt] [ra] d ts re rs de ld lka (fe sl rl rs) (AECons sm da fa AENil)
                                                                    )
                                                                )
                                                )
                    LAltsCons sm da rest@(LAltsCons _ _ _) -> case alts of
                        (alt : alts') -> case typeOfD sig g alt (logicalToHasType sig da) of
                            Is ta -> case passC1FundE sig rt ws ls lr g alt ta da of
                                PassC1Fund0 (Is ra) pa ma -> case passC1AltsE sig rt ws ls lr g alts' rest of
                                    PassC1Alts (Is ralts') pas' mas' ->
                                        PassC1Fund0
                                            (Is (RCase re (ra : ralts')))
                                            (PECase pe (PECons pa pas'))
                                            ( case me of
                                                Left () -> Left ()
                                                Right (FundE fe) -> case ma of
                                                    Left () -> Left ()
                                                    Right fa -> case mas' of
                                                        Left () -> Left ()
                                                        Right aes' ->
                                                            Right
                                                                ( FundE
                                                                    ( \sl rl rs ->
                                                                        fundCaseE sig rt ws ls rsig g sl rl q e0 hr r (alt : alts') (ra : ralts') d ts re rs de ld lka (fe sl rl rs) (AECons sm da fa aes')
                                                                    )
                                                                )
                                            )
passC1FundE sig rt ws ls lr@(MkLeastRoles rsig _) g (ECaseR q i e0 co r alts) _ der@(LTyCaseR _ de _ hco ld lka _ lalts) =
    case conPartsKArgs ld (typeOfD sig g e0 (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
        Is2 d ts -> case passC1FundE sig rt ws ls lr g e0 (tConApp d ts) de of
            PassC1Fund0 (Is re) pe me -> case passC1AltsRE sig rt ws ls lr g alts lalts of
                PassC1AltsR (Is ralts) palts ma ->
                    PassC1Fund0
                        (Is (RCaseR re ralts))
                        (PECaseR pe palts)
                        ( case me of
                            Left () -> Left ()
                            Right (FundE fe) -> case ma of
                                Left () -> Left ()
                                Right aes -> Right (FundE (\sl rl rs -> fundCaseRE sig rt ws ls rsig g sl rl q i e0 co r alts ralts d ts re rs der de hco ld lka (fe sl rl rs) aes))
                        )
passC1FundE sig rt ws ls lr g (ELet mp a e0 body) _ (LTyLet _ ka de db fr _) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r -> case passC1FundE sig rt ws ls lr (ETerm a : g) body r db of
            PassC1Fund0 (Is rb) pb mb -> case isLevel ka of
                Is L0 -> case passC1FundE sig rt ws ls lr g e0 a de of
                    PassC1Fund0 (Is re) pe me ->
                        PassC1Fund0
                            (Is (RLet re rb))
                            (PELet pe pb)
                            ( case mb of
                                Left () -> Left ()
                                Right fb -> case me of
                                    Left () -> Left ()
                                    Right (FundE fe) -> Right (FundE (\sl rl rs -> fundLetE sig rt g sl rl mp a e0 body r re rb rs de fr (fund0To1E sig rt g sl e0 a re rs de (fe sl rl rs)) fb))
                            )
                Is L1 -> case passC1FundE1 sig rt ws ls lr g e0 a de of
                    PassC1Fund1 (Is re) pe me ->
                        PassC1Fund0
                            (Is (RLet re rb))
                            (PELet pe pb)
                            ( case mb of
                                Left () -> Left ()
                                Right fb -> case me of
                                    Left () -> Left ()
                                    Right (FundE1 fe) -> Right (FundE (\sl rl rs -> fundLetE sig rt g sl rl mp a e0 body r re rb rs de fr (fe sl rl rs) fb))
                            )
passC1FundE _ _ _ _ _ _ (EFix _ b) _ (LTyFixNat{}) =
    PassC1Fund0 (Is (RFix (eraseTerm b))) PEFix (Left ())
passC1FundE _ _ _ _ _ _ (EFix _ b) _ (LTyFixNatR{}) =
    PassC1Fund0 (Is (RFix (eraseTerm b))) PEFix (Left ())
passC1FundE _ _ _ _ _ _ (EFix _ b) _ (LTyFixData{}) =
    PassC1Fund0 (Is (RFix (eraseTerm b))) PEFix (Left ())

-- | Fused Pass C1 erasure and Level 1 binary fundamental lemma with zero 'C1Mismatch'.
passC1FundE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) ->
    LogicalHasType sig g L1 e a ->
    PassC1Fund1 sig rt g e a
passC1FundE1 _ _ _ _ _ g (EVar x) _ (LTyVar l _) =
    PassC1Fund1 (Is (RVar x)) PEVar (Right (FundE1 (\sl _ rs -> fundVarE1 g sl x rs l)))
passC1FundE1 sig rt ws _ lr g (EAbsurd t co) _ der@(LTyAbsurd _ _ _) =
    PassC1Fund1 (Is RAbsurd) PEAbsurd (Right (FundE1 (\sl _ rs -> fundAbsurdE sig rt ws lr g sl t co rs der)))
passC1FundE1 sig rt ws ls lr g (ELam tm mp a body) ty (LTyLam _ ka de fr _) =
    case ty of
        TArr _ _ _ _ h2 _ _ -> case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
            Is b -> case passC1FundE1 sig rt ws ls lr (ETerm a : g) body b de of
                PassC1Fund1 (Is rb) pb mb ->
                    PassC1Fund1
                        (Is (RLam rb))
                        (PELam pb)
                        ( case mb of
                            Left () -> Left ()
                            Right fb -> Right (FundE1 (\sl rl rs -> fundLamE1 sig rt g sl rl tm mp h2 a body b rb rs ka fr fb))
                        )
passC1FundE1 sig rt ws ls lr g (ELamR tm vis mp a body) _ (LTyLamR _ _ _ de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1 sig rt ws ls lr (ERet a : g) body b de of
            PassC1Fund1 (Is rb) pb mb ->
                PassC1Fund1
                    (Is (RLam rb))
                    (PELamR pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE1 (\sl rl rs -> fundLamRE1 sig rt sl rl tm vis mp a body b rb rs fb))
                    )
passC1FundE1 sig rt ws ls lr g (EApp f u) b der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp h1 h2 a _) -> case passC1FundE1 sig rt ws ls lr g f (TArr tm mf mp h1 h2 a b) df of
            PassC1Fund1 (Is rf) pf mf' -> case passC1FundE sig rt ws ls lr g u a de of
                PassC1Fund0 (Is ru) pu mu' ->
                    PassC1Fund1
                        (Is (RApp rf ru))
                        (PEApp pf pu)
                        ( case mf' of
                            Left () -> Left ()
                            Right (FundE1 ff) -> case mu' of
                                Left () -> Left ()
                                Right (FundE fu) -> Right (FundE1 (\sl rl rs -> fundAppE1 sig rt ws g sl rl f u rf ru tm mf mp h1 h2 a b rs der (ff sl rl rs) (fu sl rl rs)))
                        )
passC1FundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (EApp f u) _ der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) -> case passC1FundE1 sig rt ws ls lr g f (TPi tm vis mp a b) df of
            PassC1Fund1 (Is rf) pf mf' -> case passC1FundE sig rt ws ls lr g u a de of
                PassC1Fund0 (Is ru) pu mu' ->
                    PassC1Fund1
                        (Is (RApp rf ru))
                        (PEApp pf pu)
                        ( case mf' of
                            Left () -> Left ()
                            Right (FundE1 ff) -> case mu' of
                                Left () -> Left ()
                                Right (FundE fu) -> Right (FundE1 (\sl rl rs -> fundAppRE1 sig rt ws rsig g sl rl f u rf ru tm vis mp a b rs der de (ff sl rl rs) (fu sl rl rs)))
                        )
passC1FundE1 sig rt ws ls lr g (ETLam tm k body) _ (LTyTLamIdx lwik _ de) = case k of
    KTy KClassSort _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy (KClassVal h) a -> case typeOfD sig (EType (KTy (KClassVal h) a) : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1 sig rt ws ls lr (EType (KTy (KClassVal h) a) : g) body b de of
            PassC1Fund1 (Is rb) pb mb ->
                PassC1Fund1
                    (Is (RBox rb))
                    (PETLam pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE1 (\sl rl rs -> fundTLamIdxE1 sig rt sl rl tm h a body b rb rs fb))
                    )
passC1FundE1 sig rt ws ls lr g (ETLam tm _ body) _ (LTyTLamType _ de) =
    case typeOfD sig (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1 sig rt ws ls lr (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g) body b de of
            PassC1Fund1 (Is rb) pb mb ->
                PassC1Fund1
                    (Is (RBox rb))
                    (PETLam pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE1 (\sl rl rs -> fundTLamTypeE1 sig rt sl rl tm body b rb rs fb))
                    )
passC1FundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (ETApp f t) _ der@(LTyTAppIdx df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy (KClassVal h) a) b) -> case passC1FundE1 sig rt ws ls lr g f (TAll tm mf (KTy (KClassVal h) a) b) df of
            PassC1Fund1 (Is rf) pf mf' ->
                PassC1Fund1
                    (Is (RUnbox rf))
                    (PETApp pf)
                    ( case mf' of
                        Left () -> Left ()
                        Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundTAppIdxE1 sig rt ws rsig g sl f rf t tm mf h a b rs der kt (ff sl rl rs)))
                    )
passC1FundE1 sig rt ws ls lr g (ETApp f t) _ der@(LTyTAppType df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) b) ->
            case passC1FundE1 sig rt ws ls lr g f (TAll tm mf (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) b) df of
                PassC1Fund1 (Is rf) pf mf' ->
                    PassC1Fund1
                        (Is (RUnbox rf))
                        (PETApp pf)
                        ( case mf' of
                            Left () -> Left ()
                            Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundTAppTypeE1 sig rt ws g sl f rf t tm mf b rs der kt (ff sl rl rs)))
                        )
passC1FundE1 sig rt ws ls lr g (ECoLam t1 t2 body) (TCoArr k1 k2 _ _ _) (LTyCoLam _ _ _ _ _ de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1 sig rt ws ls lr (ECoer t1 t2 : g) body b de of
            PassC1Fund1 (Is rb) pb mb ->
                PassC1Fund1
                    (Is (RCoLam rb))
                    (PECoLam pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE1 (\sl rl rs -> fundCoLamE1 @k1 @k2 sig rt sl rl t1 t2 body b rb rs fb))
                    )
passC1FundE1 sig rt ws ls lr g (ECoLamR t1 t2 body) _ (LTyCoLamR _ _ _ de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1 sig rt ws ls lr (ECoerR t1 t2 : g) body b de of
            PassC1Fund1 (Is rb) pb mb ->
                PassC1Fund1
                    (Is (RCoLam rb))
                    (PECoLamR pb)
                    ( case mb of
                        Left () -> Left ()
                        Right fb -> Right (FundE1 (\sl rl rs -> fundCoLamRE1 sig rt sl rl t1 t2 body b rb rs fb))
                    )
passC1FundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoApp f co) _ der@(LTyCoApp df hco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr k1 k2 t1 t2 b) -> case passC1FundE1 sig rt ws ls lr g f (TCoArr k1 k2 t1 t2 b) df of
            PassC1Fund1 (Is rf) pf mf' ->
                PassC1Fund1
                    (Is (RCoApp rf))
                    (PECoApp pf)
                    ( case mf' of
                        Left () -> Left ()
                        Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundCoAppE1 @k1 @k2 sig rt ws rsig g sl f rf co t1 t2 b rs der hco (ff sl rl rs)))
                    )
passC1FundE1 sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoAppR f rco) _ der@(LTyCoAppR df hrco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case passC1FundE1 sig rt ws ls lr g f (TCoArrR t1 t2 b) df of
            PassC1Fund1 (Is rf) pf mf' ->
                PassC1Fund1
                    (Is (RCoApp rf))
                    (PECoAppR pf)
                    ( case mf' of
                        Left () -> Left ()
                        Right (FundE1 ff) -> Right (FundE1 (\sl rl rs -> fundCoAppRE1 sig rt ws rsig g sl f rf rco t1 t2 b rs der hrco (ff sl rl rs)))
                    )
passC1FundE1 sig rt ws ls lr g (ECaseMatch e0 r m u) _ (LTyCaseMatch de _ dm du) =
    case passC1FundE sig rt ws ls lr g e0 TMatchability de of
        PassC1Fund0 (Is re) pe me -> case passC1FundE1 sig rt ws ls lr g m r dm of
            PassC1Fund1 (Is rm) pm mm -> case passC1FundE1 sig rt ws ls lr g u r du of
                PassC1Fund1 (Is ru) pu mu ->
                    PassC1Fund1
                        (Is (RCase re [rm, ru]))
                        (PECaseMatch pe pm pu)
                        ( case me of
                            Left () -> Left ()
                            Right (FundE fe) -> case mm of
                                Left () -> Left ()
                                Right (FundE1 fm) -> case mu of
                                    Left () -> Left ()
                                    Right (FundE1 fu) -> Right (FundE1 (\sl rl rs -> fundCaseMatchE1 sig rt sl rl e0 r m u re rm ru (fe sl rl rs) (fm sl rl rs) (fu sl rl rs)))
                        )
passC1FundE1 sig rt ws ls lr g (ECaseLit e0 r ks arms def) _ (LTyCaseLit de _ _ lbs ddef) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is (TPrim p) -> case passC1FundE sig rt ws ls lr g e0 (TPrim p) de of
            PassC1Fund0 (Is re) pe me -> case passC1LitsE1 sig rt ws ls lr (ETerm (TPrim p) : g) arms lbs of
                PassC1Lits1 (Is rarms) parms ml -> case passC1FundE1 sig rt ws ls lr (ETerm (TPrim p) : g) def (shiftTy Zero r) ddef of
                    PassC1Fund1 (Is rdef) pdef md ->
                        PassC1Fund1
                            (Is (RCaseLit re ks rarms rdef))
                            (PECaseLit pe parms pdef)
                            ( case me of
                                Left () -> Left ()
                                Right (FundE fe) -> case ml of
                                    Left () -> Left ()
                                    Right lits -> case md of
                                        Left () -> Left ()
                                        Right fdef -> Right (FundE1 (\sl rl rs -> fundCaseLitE1 sig rt ws g sl rl p e0 r ks arms def re rarms rdef rs de (fe sl rl rs) lits fdef))
                            )
passC1FundE1 sig rt ws ls lr g (ELet mp a e0 body) _ (LTyLet _ ka de db fr _) =
    case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
        Is r -> case passC1FundE1 sig rt ws ls lr (ETerm a : g) body r db of
            PassC1Fund1 (Is rb) pb mb -> case isLevel ka of
                Is L0 -> case passC1FundE sig rt ws ls lr g e0 a de of
                    PassC1Fund0 (Is re) pe me ->
                        PassC1Fund1
                            (Is (RLet re rb))
                            (PELet pe pb)
                            ( case mb of
                                Left () -> Left ()
                                Right fb -> case me of
                                    Left () -> Left ()
                                    Right (FundE fe) -> Right (FundE1 (\sl rl rs -> fundLetE1 sig rt g sl rl mp a e0 body r re rb rs de fr (fund0To1E sig rt g sl e0 a re rs de (fe sl rl rs)) fb))
                            )
                Is L1 -> case passC1FundE1 sig rt ws ls lr g e0 a de of
                    PassC1Fund1 (Is re) pe me ->
                        PassC1Fund1
                            (Is (RLet re rb))
                            (PELet pe pb)
                            ( case mb of
                                Left () -> Left ()
                                Right fb -> case me of
                                    Left () -> Left ()
                                    Right (FundE1 fe) -> Right (FundE1 (\sl rl rs -> fundLetE1 sig rt g sl rl mp a e0 body r re rb rs de fr (fe sl rl rs) fb))
                            )
passC1FundE1 sig rt ws ls lr g e a (LTy0To1 d0) =
    case passC1FundE sig rt ws ls lr g e a d0 of
        PassC1Fund0 (Is r) pe me ->
            PassC1Fund1
                (Is r)
                pe
                ( case me of
                    Left () -> Left ()
                    Right (FundE fe) -> Right (FundE1 (\sl rl rs -> fund0To1E sig rt g sl e a r rs d0 (fe sl rl rs)))
                )

-- | Pass C1 fundamental lemma on 'LogicalAltsOk'.
passC1AltsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (alts :: List Expr) ->
    LogicalAltsOk sig g q alts cs ts hr r ->
    PassC1Alts sig rt g q alts cs ts hr r
passC1AltsE _ _ _ _ _ _ [] LAltsNil = PassC1Alts (Is []) PENil (Right AENil)
passC1AltsE sig rt ws ls lr g (alt : alts) (LAltsCons sm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> case passC1FundE sig rt ws ls lr g alt ta da of
            PassC1Fund0 (Is ralt) pa ma -> case passC1AltsE sig rt ws ls lr g alts rest of
                PassC1Alts (Is ralts) pas mas ->
                    PassC1Alts
                        (Is (ralt : ralts))
                        (PECons pa pas)
                        ( case ma of
                            Left () -> Left ()
                            Right fa -> case mas of
                                Left () -> Left ()
                                Right aes -> Right (AECons sm da fa aes)
                        )

-- | Pass C1 fundamental lemma on 'LogicalAltsROk'.
passC1AltsRE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (alts :: List Expr) ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    PassC1AltsR sig rt g q alts cs ts i d j r
passC1AltsRE _ _ _ _ _ _ [] LAltsRNil = PassC1AltsR (Is []) PENil (Right ARENil)
passC1AltsRE sig rt ws ls lr g (alt : alts) (LAltsRCons fo fm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> case passC1FundE sig rt ws ls lr g alt ta da of
            PassC1Fund0 (Is ralt) pa ma -> case passC1AltsRE sig rt ws ls lr g alts rest of
                PassC1AltsR (Is ralts) pas mas ->
                    PassC1AltsR
                        (Is (ralt : ralts))
                        (PECons pa pas)
                        ( case ma of
                            Left () -> Left ()
                            Right fa -> case mas of
                                Left () -> Left ()
                                Right aes -> Right (ARECons fo fm da fa aes)
                        )

-- | Pass C1 fundamental lemma on 'LogicalSlotsOk'.
passC1SlotsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (es :: List Expr) ->
    LogicalSlotsOk sig g slots xs kos es env ->
    PassC1Slots sig rt g slots xs kos es env
passC1SlotsE _ _ _ _ _ _ [] LSlotsNil = PassC1Slots (Is []) PENil (Right SENil)
passC1SlotsE sig rt ws ls lr g es (LSlotsExIdx kx rest) = case passC1SlotsE sig rt ws ls lr g es rest of
    PassC1Slots rs pes ms ->
        PassC1Slots
            rs
            pes
            ( case ms of
                Left () -> Left ()
                Right sih -> Right (SEExIdx kx sih)
            )
passC1SlotsE sig rt ws ls lr g es (LSlotsEq kco rest) = case passC1SlotsE sig rt ws ls lr g es rest of
    PassC1Slots rs pes ms ->
        PassC1Slots
            rs
            pes
            ( case ms of
                Left () -> Left ()
                Right sih -> Right (SEEq kco sih)
            )
passC1SlotsE sig rt ws ls lr g es (LSlotsEqR kco rest) = case passC1SlotsE sig rt ws ls lr g es rest of
    PassC1Slots rs pes ms ->
        PassC1Slots
            rs
            pes
            ( case ms of
                Left () -> Left ()
                Right sih -> Right (SEEqR kco sih)
            )
passC1SlotsE sig rt ws ls lr g (e : es) (LSlotsPrim de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> case passC1FundE sig rt ws ls lr g e te de of
            PassC1Fund0 (Is r) pe me -> case passC1SlotsE sig rt ws ls lr g es rest of
                PassC1Slots (Is rs) pes ms ->
                    PassC1Slots
                        (Is (r : rs))
                        (PECons pe pes)
                        ( case me of
                            Left () -> Left ()
                            Right fe -> case ms of
                                Left () -> Left ()
                                Right sih -> Right (SEPrim de fe sih)
                        )
passC1SlotsE sig rt ws ls lr g (e : es) (LSlotsField _ de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> case passC1FundE sig rt ws ls lr g e te de of
            PassC1Fund0 (Is r) pe me -> case passC1SlotsE sig rt ws ls lr g es rest of
                PassC1Slots (Is rs) pes ms ->
                    PassC1Slots
                        (Is (r : rs))
                        (PECons pe pes)
                        ( case me of
                            Left () -> Left ()
                            Right fe -> case ms of
                                Left () -> Left ()
                                Right sih -> Right (SEField de fe sih)
                        )

-- | Pass C1 fundamental lemma on Level 0 'LogicalLitBranches'.
passC1LitsE ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (arms :: List Expr) ->
    LogicalLitBranches sig g L0 ks arms t ->
    PassC1Lits sig rt g ks arms t
passC1LitsE _ _ _ _ _ _ [] LLBNil = PassC1Lits (Is []) PENil (Right LENil)
passC1LitsE sig rt ws ls lr g (arm : arms) (LLBCons de rest) =
    case typeOfD sig g arm (logicalToHasType sig de) of
        Is ta -> case passC1FundE sig rt ws ls lr g arm ta de of
            PassC1Fund0 (Is rarm) pe me -> case passC1LitsE sig rt ws ls lr g arms rest of
                PassC1Lits (Is rarms) pes ms ->
                    PassC1Lits
                        (Is (rarm : rarms))
                        (PECons pe pes)
                        ( case me of
                            Left () -> Left ()
                            Right fa -> case ms of
                                Left () -> Left ()
                                Right lits -> Right (LECons fa lits)
                        )

-- | Pass C1 fundamental lemma on Level 1 'LogicalLitBranches'.
passC1LitsE1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (arms :: List Expr) ->
    LogicalLitBranches sig g L1 ks arms t ->
    PassC1Lits1 sig rt g ks arms t
passC1LitsE1 _ _ _ _ _ _ [] LLBNil = PassC1Lits1 (Is []) PENil (Right LE1Nil)
passC1LitsE1 sig rt ws ls lr g (arm : arms) (LLBCons de rest) =
    case typeOfD sig g arm (logicalToHasType sig de) of
        Is ta -> case passC1FundE1 sig rt ws ls lr g arm ta de of
            PassC1Fund1 (Is rarm) pe me -> case passC1LitsE1 sig rt ws ls lr g arms rest of
                PassC1Lits1 (Is rarms) pes ms ->
                    PassC1Lits1
                        (Is (rarm : rarms))
                        (PECons pe pes)
                        ( case me of
                            Left () -> Left ()
                            Right fa -> case ms of
                                Left () -> Left ()
                                Right lits -> Right (LE1Cons fa lits)
                        )

-- ---------------------------------------------------------------------------
-- 4. Unconditional fix-free Pass C1 fundamental lemma
-- ---------------------------------------------------------------------------

-- | Unconditional Level 0 Pass C1 output on a fix-free expression.
type PassC1Fund0Ok :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> Type
data PassC1Fund0Ok sig rt g e a where
    PassC1Fund0Ok ::
        forall sig rt g e a r.
        Is r ->
        ProofErased sig e r ->
        FundE sig rt g e a r ->
        PassC1Fund0Ok sig rt g e a

-- | Unconditional Level 1 Pass C1 output on a fix-free expression.
type PassC1Fund1Ok :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> Type
data PassC1Fund1Ok sig rt g e a where
    PassC1Fund1Ok ::
        forall sig rt g e a r.
        Is r ->
        ProofErased sig e r ->
        FundE1 sig rt g e a r ->
        PassC1Fund1Ok sig rt g e a

-- | Unconditional Pass C1 output for fix-free 'LogicalAltsOk'.
type PassC1AltsOk :: Sig -> RoleTable -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Ty -> Type
data PassC1AltsOk sig rt g q alts cs ts hr r where
    PassC1AltsOk ::
        forall sig rt g q alts cs ts hr r ralts.
        Is ralts ->
        PEList sig alts ralts ->
        AltsE sig rt g q alts cs ts hr r ralts ->
        PassC1AltsOk sig rt g q alts cs ts hr r

-- | Unconditional Pass C1 output for fix-free 'LogicalAltsROk'.
type PassC1AltsROk :: Sig -> RoleTable -> List Entry -> Ty -> List Expr -> List Con -> List Ty -> Ty -> Nat -> Nat -> Ty -> Type
data PassC1AltsROk sig rt g q alts cs ts i d j r where
    PassC1AltsROk ::
        forall sig rt g q alts cs ts i d j r ralts.
        Is ralts ->
        PEList sig alts ralts ->
        AltsRE sig rt g q alts cs ts i d j r ralts ->
        PassC1AltsROk sig rt g q alts cs ts i d j r

-- | Unconditional Pass C1 output for fix-free 'LogicalSlotsOk'.
type PassC1SlotsOk :: Sig -> RoleTable -> List Entry -> List Slot -> List Ty -> List RArg -> List Expr -> List Arg -> Type
data PassC1SlotsOk sig rt g slots xs kos es env where
    PassC1SlotsOk ::
        forall sig rt g slots xs kos es env rs.
        Is rs ->
        PEList sig es rs ->
        SlotsE sig rt g slots xs kos es env rs ->
        PassC1SlotsOk sig rt g slots xs kos es env

-- | Unconditional Pass C1 output for fix-free Level 0 'LogicalLitBranches'.
type PassC1LitsOk :: Sig -> RoleTable -> List Entry -> List PrimLit -> List Expr -> Ty -> Type
data PassC1LitsOk sig rt g ks arms t where
    PassC1LitsOk ::
        forall sig rt g ks arms t rarms.
        Is rarms ->
        PEList sig arms rarms ->
        LitE sig rt g ks arms t rarms ->
        PassC1LitsOk sig rt g ks arms t

-- | Unconditional Pass C1 output for fix-free Level 1 'LogicalLitBranches'.
type PassC1Lits1Ok :: Sig -> RoleTable -> List Entry -> List PrimLit -> List Expr -> Ty -> Type
data PassC1Lits1Ok sig rt g ks arms t where
    PassC1Lits1Ok ::
        forall sig rt g ks arms t rarms.
        Is rarms ->
        PEList sig arms rarms ->
        LitE1 sig rt g ks arms t rarms ->
        PassC1Lits1Ok sig rt g ks arms t

-- | Unconditional Level 0 Pass C1 binary fundamental lemma for fix-free expressions.
passC1FundEFixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) ->
    FixFree e ->
    LogicalHasType sig g L0 e a ->
    PassC1Fund0Ok sig rt g e a
passC1FundEFixFree sig rt _ _ (MkLeastRoles rsig _) g (EVar x) a _ (LTyVar l lrt) =
    PassC1Fund0Ok (Is (RVar x)) PEVar (FundE (\sl _ rs -> fundVarE sig rt rsig g sl x a rs l lrt))
passC1FundEFixFree _ _ _ _ _ g (EVar x) _ _ (LTyVarR l _) =
    PassC1Fund0Ok (Is (RVar x)) PEVar (FundE (\sl _ rs -> fundVarRE g sl x rs l))
passC1FundEFixFree _ _ _ _ _ g (EVar x) _ _ (LTyVarTR l _) =
    PassC1Fund0Ok (Is (RVar x)) PEVar (FundE (\sl _ rs -> fundVarTRE g sl x rs l))
passC1FundEFixFree _ _ _ _ _ _ (EMatch m) _ _ LTyMatch =
    PassC1Fund0Ok (Is (RCon Zero (matchFlagTag m) [] [])) PEMatch (FundE (\sl _ rs -> fundMatchE sl m rs))
passC1FundEFixFree _ _ _ _ _ _ EMultOne _ _ LTyMultOne =
    PassC1Fund0Ok (Is (RCon Zero (Succ (Succ Zero)) [] [])) PEMultOne (FundE (\sl _ rs -> fundMultOneE sl rs))
passC1FundEFixFree _ _ _ _ _ _ EMultMany _ _ LTyMultMany =
    PassC1Fund0Ok (Is (RCon Zero (Succ (Succ (Succ Zero))) [] [])) PEMultMany (FundE (\sl _ rs -> fundMultManyE sl rs))
passC1FundEFixFree sig rt ws ls lr g (EMultMul p q) _ ff (LTyMultMul dp dq) =
    case passC1FundEFixFree sig rt ws ls lr g p TMultiplicity (andBoolL (hasNoFix p) (hasNoFix q) ff) dp of
        PassC1Fund0Ok (Is rp) pp _ ->
            case passC1FundEFixFree sig rt ws ls lr g q TMultiplicity (andBoolR (hasNoFix p) (hasNoFix q) ff) dq of
                PassC1Fund0Ok (Is rq) pq _ ->
                    PassC1Fund0Ok
                        (Is (RCon Zero (Succ (Succ (Succ (Succ Zero)))) [TagTm, TagTm] [rp, rq]))
                        (PEMultMul pp pq)
                        (FundE (\sl _ rs -> fundMultMulE sl p q rp rq rs))
passC1FundEFixFree _ _ _ _ _ _ (ELit l) _ _ LTyLit =
    PassC1Fund0Ok (Is (RLit l)) PELit (FundE (\sl _ rs -> fundLitE sl l rs))
passC1FundEFixFree sig rt ws _ lr g (EAbsurd t co) _ _ der@(LTyAbsurd _ _ _) =
    PassC1Fund0Ok (Is RAbsurd) PEAbsurd (FundE (\sl _ rs -> fundAbsurdE sig rt ws lr g sl t co rs der))
passC1FundEFixFree sig rt ws ls lr g (ELam tm mp a body) ty ff (LTyLam _ ka de fr _) =
    case ty of
        TArr _ _ _ _ h2 _ _ -> case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
            Is b -> case passC1FundEFixFree sig rt ws ls lr (ETerm a : g) body b ff de of
                PassC1Fund0Ok (Is rb) pb fb ->
                    PassC1Fund0Ok (Is (RLam rb)) (PELam pb) (FundE (\sl rl rs -> fundLamE sig rt g sl rl tm mp h2 a body b rb rs ka fr fb))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ELamR tm vis mp a body) _ ff (LTyLamR _ _ kb de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundEFixFree sig rt ws ls lr (ERet a : g) body b ff de of
            PassC1Fund0Ok (Is rb) pb fb ->
                PassC1Fund0Ok (Is (RLam rb)) (PELamR pb) (FundE (\sl rl rs -> fundLamRE sig rt rsig g sl rl tm vis mp a body b rb rs kb fb))
passC1FundEFixFree sig rt ws ls lr g (EApp f u) b ff der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp h1 h2 a _) ->
            case passC1FundEFixFree sig rt ws ls lr g f (TArr tm mf mp h1 h2 a b) (andBoolL (hasNoFix f) (hasNoFix u) ff) df of
                PassC1Fund0Ok (Is rf) pf (FundE funF) ->
                    case passC1FundEFixFree sig rt ws ls lr g u a (andBoolR (hasNoFix f) (hasNoFix u) ff) de of
                        PassC1Fund0Ok (Is ru) pu (FundE funU) ->
                            PassC1Fund0Ok
                                (Is (RApp rf ru))
                                (PEApp pf pu)
                                (FundE (\sl rl rs -> fundAppE sig rt ws g sl rl f u rf ru tm mf mp h1 h2 a b rs der (funF sl rl rs) (funU sl rl rs)))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (EApp f u) _ ff der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) ->
            case passC1FundEFixFree sig rt ws ls lr g f (TPi tm vis mp a b) (andBoolL (hasNoFix f) (hasNoFix u) ff) df of
                PassC1Fund0Ok (Is rf) pf (FundE funF) ->
                    case passC1FundEFixFree sig rt ws ls lr g u a (andBoolR (hasNoFix f) (hasNoFix u) ff) de of
                        PassC1Fund0Ok (Is ru) pu (FundE funU) ->
                            PassC1Fund0Ok
                                (Is (RApp rf ru))
                                (PEApp pf pu)
                                (FundE (\sl rl rs -> fundAppRE sig rt ws rsig g sl rl f u rf ru tm vis mp a b rs der df (funF sl rl rs) (funU sl rl rs)))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ETLam tm k body) _ ff (LTyTLamIdx lwik kb de) = case k of
    KTy KClassSort _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy (KClassVal h) a -> case typeOfD sig (EType (KTy (KClassVal h) a) : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundEFixFree sig rt ws ls lr (EType (KTy (KClassVal h) a) : g) body b ff de of
            PassC1Fund0Ok (Is rb) pb fb ->
                PassC1Fund0Ok (Is (RBox rb)) (PETLam pb) (FundE (\sl rl rs -> fundTLamIdxE sig rt rsig g sl rl tm h a body b rb rs kb fb))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ETApp f t) _ ff der@(LTyTAppIdx df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy (KClassVal h) a) b) -> case passC1FundEFixFree sig rt ws ls lr g f (TAll tm mf (KTy (KClassVal h) a) b) ff df of
            PassC1Fund0Ok (Is rf) pf (FundE funF) ->
                PassC1Fund0Ok (Is (RUnbox rf)) (PETApp pf) (FundE (\sl rl rs -> fundTAppIdxE sig rt ws rsig g sl f rf t tm mf h a b rs der df (funF sl rl rs)))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoLam t1 t2 body) (TCoArr k1 k2 _ _ _) ff (LTyCoLam _ _ _ _ kb de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundEFixFree sig rt ws ls lr (ECoer t1 t2 : g) body b ff de of
            PassC1Fund0Ok (Is rb) pb fb ->
                PassC1Fund0Ok (Is (RCoLam rb)) (PECoLam pb) (FundE (\sl rl rs -> fundCoLamE @k1 @k2 sig rt rsig g sl rl t1 t2 body b rb rs kb fb))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoLamR t1 t2 body) _ ff (LTyCoLamR _ _ kb de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundEFixFree sig rt ws ls lr (ECoerR t1 t2 : g) body b ff de of
            PassC1Fund0Ok (Is rb) pb fb ->
                PassC1Fund0Ok (Is (RCoLam rb)) (PECoLamR pb) (FundE (\sl rl rs -> fundCoLamRE sig rt rsig g sl rl t1 t2 body b rb rs kb fb))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoApp f co) _ ff der@(LTyCoApp df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr k1 k2 t1 t2 b) -> case passC1FundEFixFree sig rt ws ls lr g f (TCoArr k1 k2 t1 t2 b) ff df of
            PassC1Fund0Ok (Is rf) pf (FundE funF) ->
                PassC1Fund0Ok (Is (RCoApp rf)) (PECoApp pf) (FundE (\sl rl rs -> fundCoAppE @k1 @k2 sig rt ws rsig g sl f rf co t1 t2 b rs der df (funF sl rl rs)))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoAppR f rco) _ ff der@(LTyCoAppR df _) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case passC1FundEFixFree sig rt ws ls lr g f (TCoArrR t1 t2 b) ff df of
            PassC1Fund0Ok (Is rf) pf (FundE funF) ->
                PassC1Fund0Ok (Is (RCoApp rf)) (PECoAppR pf) (FundE (\sl rl rs -> fundCoAppRE sig rt ws rsig g sl f rf rco t1 t2 b rs der df (funF sl rl rs)))
passC1FundEFixFree sig rt ws ls lr g (ECast e0 co) a ff (LTyCastPrim de hco _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundEFixFree sig rt ws ls lr g e0 te ff de of
            PassC1Fund0Ok (Is r) pe (FundE fe) ->
                PassC1Fund0Ok (Is r) (PECast pe) (FundE (\sl rl rs -> fundCastE sig rt ws ls lr g sl e0 r co te a rs de hco LKPrim (fe sl rl rs)))
passC1FundEFixFree sig rt ws ls lr g (ECast e0 co) a ff (LTyCast de hco kt2) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundEFixFree sig rt ws ls lr g e0 te ff de of
            PassC1Fund0Ok (Is r) pe (FundE fe) ->
                PassC1Fund0Ok (Is r) (PECast pe) (FundE (\sl rl rs -> fundCastE sig rt ws ls lr g sl e0 r co te a rs de hco kt2 (fe sl rl rs)))
passC1FundEFixFree sig rt ws ls lr g (ECastR e0 rco) a ff (LTyCastRPrim de hrco _) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundEFixFree sig rt ws ls lr g e0 te ff de of
            PassC1Fund0Ok (Is r) pe (FundE fe) ->
                PassC1Fund0Ok (Is r) (PECastR pe) (FundE (\sl rl rs -> fundCastRE sig rt ws ls lr g sl e0 r rco te a rs de hrco LKPrim (fe sl rl rs)))
passC1FundEFixFree sig rt ws ls lr g (ECastR e0 rco) a ff (LTyCastR de hrco kt2) =
    case typeOfD sig g e0 (logicalToHasType sig de) of
        Is te -> case passC1FundEFixFree sig rt ws ls lr g e0 te ff de of
            PassC1Fund0Ok (Is r) pe (FundE fe) ->
                PassC1Fund0Ok (Is r) (PECastR pe) (FundE (\sl rl rs -> fundCastRE sig rt ws ls lr g sl e0 r rco te a rs de hrco kt2 (fe sl rl rs)))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECon d j ts ord xs kos es) _ ff der@(LTyCon ld lcon lka slots) =
    case passC1SlotsEFixFree sig rt ws ls lr g es ff slots of
        PassC1SlotsOk (Is rs0) pes sih ->
            PassC1Fund0Ok (Is (RCon (Succ d) j ord rs0)) (PECon pes) (FundE (\sl rl rs -> fundConE sig rt ws ls rsig g sl rl d j ts xs kos es rs0 rs ld lcon lka der sih))
passC1FundEFixFree sig rt ws ls lr g (ECaseMatch e0 r m u) _ ff (LTyCaseMatch de _ dm du) =
    let ffe = andBoolL (hasNoFix e0) (andBool (hasNoFix m) (hasNoFix u)) ff
        ffmu = andBoolR (hasNoFix e0) (andBool (hasNoFix m) (hasNoFix u)) ff
        ffm = andBoolL (hasNoFix m) (hasNoFix u) ffmu
        ffu = andBoolR (hasNoFix m) (hasNoFix u) ffmu
     in case passC1FundEFixFree sig rt ws ls lr g e0 TMatchability ffe de of
            PassC1Fund0Ok (Is re) pe (FundE fe) -> case passC1FundEFixFree sig rt ws ls lr g m r ffm dm of
                PassC1Fund0Ok (Is rm) pm (FundE fm) -> case passC1FundEFixFree sig rt ws ls lr g u r ffu du of
                    PassC1Fund0Ok (Is ru) pu (FundE fu) ->
                        PassC1Fund0Ok
                            (Is (RCase re [rm, ru]))
                            (PECaseMatch pe pm pu)
                            (FundE (\sl rl rs -> fundCaseMatchE sig rt sl rl e0 r m u re rm ru (fe sl rl rs) (fm sl rl rs) (fu sl rl rs)))
passC1FundEFixFree sig rt ws ls lr g (ECaseLit e0 r ks arms def) _ ff (LTyCaseLit de _ _ lbs ddef) =
    let ffe = andBoolL (hasNoFix e0) (andBool (hasNoFixList arms) (hasNoFix def)) ff
        ffad = andBoolR (hasNoFix e0) (andBool (hasNoFixList arms) (hasNoFix def)) ff
        ffa = andBoolL (hasNoFixList arms) (hasNoFix def) ffad
        ffd = andBoolR (hasNoFixList arms) (hasNoFix def) ffad
     in case typeOfD sig g e0 (logicalToHasType sig de) of
            Is (TPrim p) -> case passC1FundEFixFree sig rt ws ls lr g e0 (TPrim p) ffe de of
                PassC1Fund0Ok (Is re) pe (FundE fe) -> case passC1LitsEFixFree sig rt ws ls lr (ETerm (TPrim p) : g) arms ffa lbs of
                    PassC1LitsOk (Is rarms) parms lits -> case passC1FundEFixFree sig rt ws ls lr (ETerm (TPrim p) : g) def (shiftTy Zero r) ffd ddef of
                        PassC1Fund0Ok (Is rdef) pdef fdef ->
                            PassC1Fund0Ok
                                (Is (RCaseLit re ks rarms rdef))
                                (PECaseLit pe parms pdef)
                                (FundE (\sl rl rs -> fundCaseLitE sig rt ws g sl rl p e0 r ks arms def re rarms rdef rs de (fe sl rl rs) lits fdef))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECase q e0 r alts) _ ff (LTyCase _ de ld lka hrW lalts) =
    let ffe = andBoolL (hasNoFix e0) (hasNoFixList alts) ff
        ffas = andBoolR (hasNoFix e0) (hasNoFixList alts) ff
     in case runtimeHeadH hrW of
            Is hr -> case conPartsKArgs ld (typeOfD sig g e0 (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
                Is2 d ts -> case passC1FundEFixFree sig rt ws ls lr g e0 (tConApp d ts) ffe de of
                    PassC1Fund0Ok (Is re) pe (FundE fe) -> case lalts of
                        LAltsNil ->
                            PassC1Fund0Ok
                                (Is (RCase re []))
                                (PECase pe PENil)
                                (FundE (\sl rl rs -> fundCaseE sig rt ws ls rsig g sl rl q e0 hr r [] [] d ts re rs de ld lka (fe sl rl rs) AENil))
                        LAltsCons sm da LAltsNil -> case alts of
                            [alt] ->
                                let ffa = andBoolL (hasNoFix alt) True ffas
                                 in case typeOfD sig g alt (logicalToHasType sig da) of
                                        Is ta -> case passC1FundEFixFree sig rt ws ls lr g alt ta ffa da of
                                            PassC1Fund0Ok (Is ra) pa fa -> case lookupVal sig ld of
                                                Is (MkDecl _ [MkCon slots]) -> case noFieldSlots slots of
                                                    Just nf ->
                                                        PassC1Fund0Ok
                                                            (Is (rApplyOrd (slotOrder slots) ra []))
                                                            (PECaseProof (slotOrder slots) pe pa)
                                                            (FundE (\sl rl rs -> fundCaseProofE sig rt ws ls rsig g sl rl q e0 hr r alt ra slots d ts re rs de ld lka nf (fe sl rl rs) (AECons sm da fa AENil)))
                                                    Nothing ->
                                                        PassC1Fund0Ok
                                                            (Is (RCase re [ra]))
                                                            (PECase pe (PECons pa PENil))
                                                            (FundE (\sl rl rs -> fundCaseE sig rt ws ls rsig g sl rl q e0 hr r [alt] [ra] d ts re rs de ld lka (fe sl rl rs) (AECons sm da fa AENil)))
                        LAltsCons sm da rest@(LAltsCons _ _ _) -> case alts of
                            (alt : alts') ->
                                let ffa = andBoolL (hasNoFix alt) (hasNoFixList alts') ffas
                                    ffr = andBoolR (hasNoFix alt) (hasNoFixList alts') ffas
                                 in case typeOfD sig g alt (logicalToHasType sig da) of
                                        Is ta -> case passC1FundEFixFree sig rt ws ls lr g alt ta ffa da of
                                            PassC1Fund0Ok (Is ra) pa fa -> case passC1AltsEFixFree sig rt ws ls lr g alts' ffr rest of
                                                PassC1AltsOk (Is ralts') pas' aes' ->
                                                    PassC1Fund0Ok
                                                        (Is (RCase re (ra : ralts')))
                                                        (PECase pe (PECons pa pas'))
                                                        (FundE (\sl rl rs -> fundCaseE sig rt ws ls rsig g sl rl q e0 hr r (alt : alts') (ra : ralts') d ts re rs de ld lka (fe sl rl rs) (AECons sm da fa aes')))
passC1FundEFixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECaseR q i e0 co r alts) _ ff der@(LTyCaseR _ de _ hco ld lka _ lalts) =
    let ffe = andBoolL (hasNoFix e0) (hasNoFixList alts) ff
        ffas = andBoolR (hasNoFix e0) (hasNoFixList alts) ff
     in case conPartsKArgs ld (typeOfD sig g e0 (logicalToHasType sig de)) (logicalKArgsToKArgs sig lka) of
            Is2 d ts -> case passC1FundEFixFree sig rt ws ls lr g e0 (tConApp d ts) ffe de of
                PassC1Fund0Ok (Is re) pe (FundE fe) -> case passC1AltsREFixFree sig rt ws ls lr g alts ffas lalts of
                    PassC1AltsROk (Is ralts) palts aes ->
                        PassC1Fund0Ok
                            (Is (RCaseR re ralts))
                            (PECaseR pe palts)
                            (FundE (\sl rl rs -> fundCaseRE sig rt ws ls rsig g sl rl q i e0 co r alts ralts d ts re rs der de hco ld lka (fe sl rl rs) aes))
passC1FundEFixFree sig rt ws ls lr g (ELet mp a e0 body) _ ff (LTyLet _ ka de db fr _) =
    let ffe = andBoolL (hasNoFix e0) (hasNoFix body) ff
        ffb = andBoolR (hasNoFix e0) (hasNoFix body) ff
     in case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
            Is r -> case passC1FundEFixFree sig rt ws ls lr (ETerm a : g) body r ffb db of
                PassC1Fund0Ok (Is rb) pb fb -> case isLevel ka of
                    Is L0 -> case passC1FundEFixFree sig rt ws ls lr g e0 a ffe de of
                        PassC1Fund0Ok (Is re) pe (FundE fe) ->
                            PassC1Fund0Ok
                                (Is (RLet re rb))
                                (PELet pe pb)
                                (FundE (\sl rl rs -> fundLetE sig rt g sl rl mp a e0 body r re rb rs de fr (fund0To1E sig rt g sl e0 a re rs de (fe sl rl rs)) fb))
                    Is L1 -> case passC1FundE1FixFree sig rt ws ls lr g e0 a ffe de of
                        PassC1Fund1Ok (Is re) pe (FundE1 fe) ->
                            PassC1Fund0Ok
                                (Is (RLet re rb))
                                (PELet pe pb)
                                (FundE (\sl rl rs -> fundLetE sig rt g sl rl mp a e0 body r re rb rs de fr (fe sl rl rs) fb))
passC1FundEFixFree _ _ _ _ _ _ (EFix _ _) _ ff (LTyFixNat{}) = case ff of {}
passC1FundEFixFree _ _ _ _ _ _ (EFix _ _) _ ff (LTyFixNatR{}) = case ff of {}
passC1FundEFixFree _ _ _ _ _ _ (EFix _ _) _ ff (LTyFixData{}) = case ff of {}

-- | Unconditional Level 1 Pass C1 binary fundamental lemma for fix-free expressions.
passC1FundE1FixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) ->
    FixFree e ->
    LogicalHasType sig g L1 e a ->
    PassC1Fund1Ok sig rt g e a
passC1FundE1FixFree _ _ _ _ _ g (EVar x) _ _ (LTyVar l _) =
    PassC1Fund1Ok (Is (RVar x)) PEVar (FundE1 (\sl _ rs -> fundVarE1 g sl x rs l))
passC1FundE1FixFree sig rt ws _ lr g (EAbsurd t co) _ _ der@(LTyAbsurd _ _ _) =
    PassC1Fund1Ok (Is RAbsurd) PEAbsurd (FundE1 (\sl _ rs -> fundAbsurdE sig rt ws lr g sl t co rs der))
passC1FundE1FixFree sig rt ws ls lr g (ELam tm mp a body) ty ff (LTyLam _ ka de fr _) =
    case ty of
        TArr _ _ _ _ h2 _ _ -> case typeOfD sig (ETerm a : g) body (logicalToHasType sig de) of
            Is b -> case passC1FundE1FixFree sig rt ws ls lr (ETerm a : g) body b ff de of
                PassC1Fund1Ok (Is rb) pb fb ->
                    PassC1Fund1Ok (Is (RLam rb)) (PELam pb) (FundE1 (\sl rl rs -> fundLamE1 sig rt g sl rl tm mp h2 a body b rb rs ka fr fb))
passC1FundE1FixFree sig rt ws ls lr g (ELamR tm vis mp a body) _ ff (LTyLamR _ _ _ de) =
    case typeOfD sig (ERet a : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1FixFree sig rt ws ls lr (ERet a : g) body b ff de of
            PassC1Fund1Ok (Is rb) pb fb ->
                PassC1Fund1Ok (Is (RLam rb)) (PELamR pb) (FundE1 (\sl rl rs -> fundLamRE1 sig rt sl rl tm vis mp a body b rb rs fb))
passC1FundE1FixFree sig rt ws ls lr g (EApp f u) b ff der@(LTyApp df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TArr tm mf mp h1 h2 a _) ->
            case passC1FundE1FixFree sig rt ws ls lr g f (TArr tm mf mp h1 h2 a b) (andBoolL (hasNoFix f) (hasNoFix u) ff) df of
                PassC1Fund1Ok (Is rf) pf (FundE1 funF) ->
                    case passC1FundEFixFree sig rt ws ls lr g u a (andBoolR (hasNoFix f) (hasNoFix u) ff) de of
                        PassC1Fund0Ok (Is ru) pu (FundE funU) ->
                            PassC1Fund1Ok
                                (Is (RApp rf ru))
                                (PEApp pf pu)
                                (FundE1 (\sl rl rs -> fundAppE1 sig rt ws g sl rl f u rf ru tm mf mp h1 h2 a b rs der (funF sl rl rs) (funU sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (EApp f u) _ ff der@(LTyAppR df de) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TPi tm vis mp a b) ->
            case passC1FundE1FixFree sig rt ws ls lr g f (TPi tm vis mp a b) (andBoolL (hasNoFix f) (hasNoFix u) ff) df of
                PassC1Fund1Ok (Is rf) pf (FundE1 funF) ->
                    case passC1FundEFixFree sig rt ws ls lr g u a (andBoolR (hasNoFix f) (hasNoFix u) ff) de of
                        PassC1Fund0Ok (Is ru) pu (FundE funU) ->
                            PassC1Fund1Ok
                                (Is (RApp rf ru))
                                (PEApp pf pu)
                                (FundE1 (\sl rl rs -> fundAppRE1 sig rt ws rsig g sl rl f u rf ru tm vis mp a b rs der de (funF sl rl rs) (funU sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr g (ETLam tm k body) _ ff (LTyTLamIdx lwik _ de) = case k of
    KTy KClassSort _ -> case lwik of {}
    KFun _ _ _ -> case lwik of {}
    KCoFun _ _ _ -> case lwik of {}
    KTy (KClassVal h) a -> case typeOfD sig (EType (KTy (KClassVal h) a) : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1FixFree sig rt ws ls lr (EType (KTy (KClassVal h) a) : g) body b ff de of
            PassC1Fund1Ok (Is rb) pb fb ->
                PassC1Fund1Ok (Is (RBox rb)) (PETLam pb) (FundE1 (\sl rl rs -> fundTLamIdxE1 sig rt sl rl tm h a body b rb rs fb))
passC1FundE1FixFree sig rt ws ls lr g (ETLam tm _ body) _ ff (LTyTLamType _ de) =
    case typeOfD sig (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1FixFree sig rt ws ls lr (EType (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) : g) body b ff de of
            PassC1Fund1Ok (Is rb) pb fb ->
                PassC1Fund1Ok (Is (RBox rb)) (PETLam pb) (FundE1 (\sl rl rs -> fundTLamTypeE1 sig rt sl rl tm body b rb rs fb))
passC1FundE1FixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ETApp f t) _ ff der@(LTyTAppIdx df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy (KClassVal h) a) b) -> case passC1FundE1FixFree sig rt ws ls lr g f (TAll tm mf (KTy (KClassVal h) a) b) ff df of
            PassC1Fund1Ok (Is rf) pf (FundE1 funF) ->
                PassC1Fund1Ok (Is (RUnbox rf)) (PETApp pf) (FundE1 (\sl rl rs -> fundTAppIdxE1 sig rt ws rsig g sl f rf t tm mf h a b rs der kt (funF sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr g (ETApp f t) _ ff der@(LTyTAppType df kt) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TAll tm mf (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) b) ->
            case passC1FundE1FixFree sig rt ws ls lr g f (TAll tm mf (KTy KClassSort (TTypeHead SortType (TRepBoxed (TLevVal LevLifted)))) b) ff df of
                PassC1Fund1Ok (Is rf) pf (FundE1 funF) ->
                    PassC1Fund1Ok (Is (RUnbox rf)) (PETApp pf) (FundE1 (\sl rl rs -> fundTAppTypeE1 sig rt ws g sl f rf t tm mf b rs der kt (funF sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr g (ECoLam t1 t2 body) (TCoArr k1 k2 _ _ _) ff (LTyCoLam _ _ _ _ _ de) =
    case typeOfD sig (ECoer t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1FixFree sig rt ws ls lr (ECoer t1 t2 : g) body b ff de of
            PassC1Fund1Ok (Is rb) pb fb ->
                PassC1Fund1Ok (Is (RCoLam rb)) (PECoLam pb) (FundE1 (\sl rl rs -> fundCoLamE1 @k1 @k2 sig rt sl rl t1 t2 body b rb rs fb))
passC1FundE1FixFree sig rt ws ls lr g (ECoLamR t1 t2 body) _ ff (LTyCoLamR _ _ _ de) =
    case typeOfD sig (ECoerR t1 t2 : g) body (logicalToHasType sig de) of
        Is b -> case passC1FundE1FixFree sig rt ws ls lr (ECoerR t1 t2 : g) body b ff de of
            PassC1Fund1Ok (Is rb) pb fb ->
                PassC1Fund1Ok (Is (RCoLam rb)) (PECoLamR pb) (FundE1 (\sl rl rs -> fundCoLamRE1 sig rt sl rl t1 t2 body b rb rs fb))
passC1FundE1FixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoApp f co) _ ff der@(LTyCoApp df hco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArr k1 k2 t1 t2 b) -> case passC1FundE1FixFree sig rt ws ls lr g f (TCoArr k1 k2 t1 t2 b) ff df of
            PassC1Fund1Ok (Is rf) pf (FundE1 funF) ->
                PassC1Fund1Ok (Is (RCoApp rf)) (PECoApp pf) (FundE1 (\sl rl rs -> fundCoAppE1 @k1 @k2 sig rt ws rsig g sl f rf co t1 t2 b rs der hco (funF sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr@(MkLeastRoles rsig _) g (ECoAppR f rco) _ ff der@(LTyCoAppR df hrco) =
    case typeOfD sig g f (logicalToHasType sig df) of
        Is (TCoArrR t1 t2 b) -> case passC1FundE1FixFree sig rt ws ls lr g f (TCoArrR t1 t2 b) ff df of
            PassC1Fund1Ok (Is rf) pf (FundE1 funF) ->
                PassC1Fund1Ok (Is (RCoApp rf)) (PECoAppR pf) (FundE1 (\sl rl rs -> fundCoAppRE1 sig rt ws rsig g sl f rf rco t1 t2 b rs der hrco (funF sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr g (ECaseMatch e0 r m u) _ ff (LTyCaseMatch de _ dm du) =
    let ffe = andBoolL (hasNoFix e0) (andBool (hasNoFix m) (hasNoFix u)) ff
        ffmu = andBoolR (hasNoFix e0) (andBool (hasNoFix m) (hasNoFix u)) ff
        ffm = andBoolL (hasNoFix m) (hasNoFix u) ffmu
        ffu = andBoolR (hasNoFix m) (hasNoFix u) ffmu
     in case passC1FundEFixFree sig rt ws ls lr g e0 TMatchability ffe de of
            PassC1Fund0Ok (Is re) pe (FundE fe) -> case passC1FundE1FixFree sig rt ws ls lr g m r ffm dm of
                PassC1Fund1Ok (Is rm) pm (FundE1 fm) -> case passC1FundE1FixFree sig rt ws ls lr g u r ffu du of
                    PassC1Fund1Ok (Is ru) pu (FundE1 fu) ->
                        PassC1Fund1Ok
                            (Is (RCase re [rm, ru]))
                            (PECaseMatch pe pm pu)
                            (FundE1 (\sl rl rs -> fundCaseMatchE1 sig rt sl rl e0 r m u re rm ru (fe sl rl rs) (fm sl rl rs) (fu sl rl rs)))
passC1FundE1FixFree sig rt ws ls lr g (ECaseLit e0 r ks arms def) _ ff (LTyCaseLit de _ _ lbs ddef) =
    let ffe = andBoolL (hasNoFix e0) (andBool (hasNoFixList arms) (hasNoFix def)) ff
        ffad = andBoolR (hasNoFix e0) (andBool (hasNoFixList arms) (hasNoFix def)) ff
        ffa = andBoolL (hasNoFixList arms) (hasNoFix def) ffad
        ffd = andBoolR (hasNoFixList arms) (hasNoFix def) ffad
     in case typeOfD sig g e0 (logicalToHasType sig de) of
            Is (TPrim p) -> case passC1FundEFixFree sig rt ws ls lr g e0 (TPrim p) ffe de of
                PassC1Fund0Ok (Is re) pe (FundE fe) -> case passC1LitsE1FixFree sig rt ws ls lr (ETerm (TPrim p) : g) arms ffa lbs of
                    PassC1Lits1Ok (Is rarms) parms lits -> case passC1FundE1FixFree sig rt ws ls lr (ETerm (TPrim p) : g) def (shiftTy Zero r) ffd ddef of
                        PassC1Fund1Ok (Is rdef) pdef fdef ->
                            PassC1Fund1Ok
                                (Is (RCaseLit re ks rarms rdef))
                                (PECaseLit pe parms pdef)
                                (FundE1 (\sl rl rs -> fundCaseLitE1 sig rt ws g sl rl p e0 r ks arms def re rarms rdef rs de (fe sl rl rs) lits fdef))
passC1FundE1FixFree sig rt ws ls lr g (ELet mp a e0 body) _ ff (LTyLet _ ka de db fr _) =
    let ffe = andBoolL (hasNoFix e0) (hasNoFix body) ff
        ffb = andBoolR (hasNoFix e0) (hasNoFix body) ff
     in case typeOfD sig (ETerm a : g) body (logicalToHasType sig db) of
            Is r -> case passC1FundE1FixFree sig rt ws ls lr (ETerm a : g) body r ffb db of
                PassC1Fund1Ok (Is rb) pb fb -> case isLevel ka of
                    Is L0 -> case passC1FundEFixFree sig rt ws ls lr g e0 a ffe de of
                        PassC1Fund0Ok (Is re) pe (FundE fe) ->
                            PassC1Fund1Ok
                                (Is (RLet re rb))
                                (PELet pe pb)
                                (FundE1 (\sl rl rs -> fundLetE1 sig rt g sl rl mp a e0 body r re rb rs de fr (fund0To1E sig rt g sl e0 a re rs de (fe sl rl rs)) fb))
                    Is L1 -> case passC1FundE1FixFree sig rt ws ls lr g e0 a ffe de of
                        PassC1Fund1Ok (Is re) pe (FundE1 fe) ->
                            PassC1Fund1Ok
                                (Is (RLet re rb))
                                (PELet pe pb)
                                (FundE1 (\sl rl rs -> fundLetE1 sig rt g sl rl mp a e0 body r re rb rs de fr (fe sl rl rs) fb))
passC1FundE1FixFree sig rt ws ls lr g e a ff (LTy0To1 d0) =
    case passC1FundEFixFree sig rt ws ls lr g e a ff d0 of
        PassC1Fund0Ok (Is r) pe (FundE fe) ->
            PassC1Fund1Ok (Is r) pe (FundE1 (\sl rl rs -> fund0To1E sig rt g sl e a r rs d0 (fe sl rl rs)))

-- | Unconditional fix-free Pass C1 on 'LogicalAltsOk'.
passC1AltsEFixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (alts :: List Expr) ->
    FixFreeList alts ->
    LogicalAltsOk sig g q alts cs ts hr r ->
    PassC1AltsOk sig rt g q alts cs ts hr r
passC1AltsEFixFree _ _ _ _ _ _ [] _ LAltsNil = PassC1AltsOk (Is []) PENil AENil
passC1AltsEFixFree sig rt ws ls lr g (alt : alts) ff (LAltsCons sm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> case passC1FundEFixFree sig rt ws ls lr g alt ta (andBoolL (hasNoFix alt) (hasNoFixList alts) ff) da of
            PassC1Fund0Ok (Is ralt) pa fa -> case passC1AltsEFixFree sig rt ws ls lr g alts (andBoolR (hasNoFix alt) (hasNoFixList alts) ff) rest of
                PassC1AltsOk (Is ralts) pas aes -> PassC1AltsOk (Is (ralt : ralts)) (PECons pa pas) (AECons sm da fa aes)

-- | Unconditional fix-free Pass C1 on 'LogicalAltsROk'.
passC1AltsREFixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (alts :: List Expr) ->
    FixFreeList alts ->
    LogicalAltsROk sig g q alts cs ts i d j r ->
    PassC1AltsROk sig rt g q alts cs ts i d j r
passC1AltsREFixFree _ _ _ _ _ _ [] _ LAltsRNil = PassC1AltsROk (Is []) PENil ARENil
passC1AltsREFixFree sig rt ws ls lr g (alt : alts) ff (LAltsRCons fo fm da rest) =
    case typeOfD sig g alt (logicalToHasType sig da) of
        Is ta -> case passC1FundEFixFree sig rt ws ls lr g alt ta (andBoolL (hasNoFix alt) (hasNoFixList alts) ff) da of
            PassC1Fund0Ok (Is ralt) pa fa -> case passC1AltsREFixFree sig rt ws ls lr g alts (andBoolR (hasNoFix alt) (hasNoFixList alts) ff) rest of
                PassC1AltsROk (Is ralts) pas aes -> PassC1AltsROk (Is (ralt : ralts)) (PECons pa pas) (ARECons fo fm da fa aes)

-- | Unconditional fix-free Pass C1 on 'LogicalSlotsOk'.
passC1SlotsEFixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (es :: List Expr) ->
    FixFreeList es ->
    LogicalSlotsOk sig g slots xs kos es env ->
    PassC1SlotsOk sig rt g slots xs kos es env
passC1SlotsEFixFree _ _ _ _ _ _ [] _ LSlotsNil = PassC1SlotsOk (Is []) PENil SENil
passC1SlotsEFixFree sig rt ws ls lr g es ff (LSlotsExIdx kx rest) = case passC1SlotsEFixFree sig rt ws ls lr g es ff rest of
    PassC1SlotsOk rs pes sih -> PassC1SlotsOk rs pes (SEExIdx kx sih)
passC1SlotsEFixFree sig rt ws ls lr g es ff (LSlotsEq kco rest) = case passC1SlotsEFixFree sig rt ws ls lr g es ff rest of
    PassC1SlotsOk rs pes sih -> PassC1SlotsOk rs pes (SEEq kco sih)
passC1SlotsEFixFree sig rt ws ls lr g es ff (LSlotsEqR kco rest) = case passC1SlotsEFixFree sig rt ws ls lr g es ff rest of
    PassC1SlotsOk rs pes sih -> PassC1SlotsOk rs pes (SEEqR kco sih)
passC1SlotsEFixFree sig rt ws ls lr g (e : es) ff (LSlotsPrim de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> case passC1FundEFixFree sig rt ws ls lr g e te (andBoolL (hasNoFix e) (hasNoFixList es) ff) de of
            PassC1Fund0Ok (Is r) pe fe -> case passC1SlotsEFixFree sig rt ws ls lr g es (andBoolR (hasNoFix e) (hasNoFixList es) ff) rest of
                PassC1SlotsOk (Is rs) pes sih -> PassC1SlotsOk (Is (r : rs)) (PECons pe pes) (SEPrim de fe sih)
passC1SlotsEFixFree sig rt ws ls lr g (e : es) ff (LSlotsField _ de rest) =
    case typeOfD sig g e (logicalToHasType sig de) of
        Is te -> case passC1FundEFixFree sig rt ws ls lr g e te (andBoolL (hasNoFix e) (hasNoFixList es) ff) de of
            PassC1Fund0Ok (Is r) pe fe -> case passC1SlotsEFixFree sig rt ws ls lr g es (andBoolR (hasNoFix e) (hasNoFixList es) ff) rest of
                PassC1SlotsOk (Is rs) pes sih -> PassC1SlotsOk (Is (r : rs)) (PECons pe pes) (SEField de fe sih)

-- | Unconditional fix-free Pass C1 on Level 0 'LogicalLitBranches'.
passC1LitsEFixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (arms :: List Expr) ->
    FixFreeList arms ->
    LogicalLitBranches sig g L0 ks arms t ->
    PassC1LitsOk sig rt g ks arms t
passC1LitsEFixFree _ _ _ _ _ _ [] _ LLBNil = PassC1LitsOk (Is []) PENil LENil
passC1LitsEFixFree sig rt ws ls lr g (arm : arms) ff (LLBCons de rest) =
    case typeOfD sig g arm (logicalToHasType sig de) of
        Is ta -> case passC1FundEFixFree sig rt ws ls lr g arm ta (andBoolL (hasNoFix arm) (hasNoFixList arms) ff) de of
            PassC1Fund0Ok (Is rarm) pe fa -> case passC1LitsEFixFree sig rt ws ls lr g arms (andBoolR (hasNoFix arm) (hasNoFixList arms) ff) rest of
                PassC1LitsOk (Is rarms) pes lits -> PassC1LitsOk (Is (rarm : rarms)) (PECons pe pes) (LECons fa lits)

-- | Unconditional fix-free Pass C1 on Level 1 'LogicalLitBranches'.
passC1LitsE1FixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (arms :: List Expr) ->
    FixFreeList arms ->
    LogicalLitBranches sig g L1 ks arms t ->
    PassC1Lits1Ok sig rt g ks arms t
passC1LitsE1FixFree _ _ _ _ _ _ [] _ LLBNil = PassC1Lits1Ok (Is []) PENil LE1Nil
passC1LitsE1FixFree sig rt ws ls lr g (arm : arms) ff (LLBCons de rest) =
    case typeOfD sig g arm (logicalToHasType sig de) of
        Is ta -> case passC1FundE1FixFree sig rt ws ls lr g arm ta (andBoolL (hasNoFix arm) (hasNoFixList arms) ff) de of
            PassC1Fund1Ok (Is rarm) pe fa -> case passC1LitsE1FixFree sig rt ws ls lr g arms (andBoolR (hasNoFix arm) (hasNoFixList arms) ff) rest of
                PassC1Lits1Ok (Is rarms) pes lits -> PassC1Lits1Ok (Is (rarm : rarms)) (PECons pe pes) (LE1Cons fa lits)

-- ---------------------------------------------------------------------------
-- 5. Strengthened closed and open Pass C1 erasure soundness
-- ---------------------------------------------------------------------------

-- | Field types read from 'SlotsOk'.
type FieldTypesC1 :: Sig -> List Expr -> Type
data FieldTypesC1 sig es where
    FTC1Nil :: FieldTypesC1 sig []
    FTC1Cons :: HasType sig [] e a -> FieldTypesC1 sig es -> FieldTypesC1 sig (e : es)

-- | Extract field typing derivations from 'SlotsOk'.
slotsTypesC1 :: SlotsOk sig [] slots xs kos es env -> FieldTypesC1 sig es
slotsTypesC1 SlotsNil = FTC1Nil
slotsTypesC1 (SlotsEx _ rest) = slotsTypesC1 rest
slotsTypesC1 (SlotsEq _ rest) = slotsTypesC1 rest
slotsTypesC1 (SlotsEqR _ rest) = slotsTypesC1 rest
slotsTypesC1 (SlotsPrim de rest) = FTC1Cons de (slotsTypesC1 rest)
slotsTypesC1 (SlotsSizeOrd _ rest) = slotsTypesC1 rest
slotsTypesC1 (SlotsField _ de rest) = FTC1Cons de (slotsTypesC1 rest)

-- | A source reduction to @v@ through cast layers.
type CastPathC1 :: Sig -> Expr -> Expr -> Type
data CastPathC1 sig e v where
    CPC1Steps :: StepsTo sig [] e v -> CastPathC1 sig e v
    CPC1Cast :: StepsTo sig [] e (ECast e0 c0) -> CastPathC1 sig e0 v -> CastPathC1 sig e v
    CPC1CastR :: StepsTo sig [] e (ECastR e0 r0) -> CastPathC1 sig e0 v -> CastPathC1 sig e v

-- | Build a source observation along a cast path.
pathSObsC1 :: CastPathC1 sig e (ECon d j ts ord xs kos es) -> SObsList sig es os -> SObs sig e (OCon (Succ d) j os)
pathSObsC1 (CPC1Steps st) so = SObsCon st so
pathSObsC1 (CPC1Cast st p) so = SObsCast st (pathSObsC1 p so)
pathSObsC1 (CPC1CastR st p) so = SObsCastR st (pathSObsC1 p so)

-- | Result of following cast layers of a 'ConValO'.
type ConReachC1 :: Sig -> Expr -> Expr -> Type
data ConReachC1 sig e v where
    ConReachC1 :: CastPathC1 sig e v -> RStepsTo (eraseTerm e) (eraseTerm v) -> HasType sig [] v t -> ConReachC1 sig e v

-- | Follow the cast layers of a 'ConValO' to its constructor.
conReachC1 ::
    forall t.
    foreach (sig :: Sig) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) (j :: Nat) (ts :: List Ty) (ord :: List SlotTag) (xs :: List Ty) (kos :: List RArg) (es :: List Expr) ->
    HasType sig [] e t ->
    ConValO sig d [] e j ts ord xs kos es ->
    ConReachC1 sig e (ECon d j ts ord xs kos es)
conReachC1 sig ws d e j ts ord xs kos es de (CVBare ncs _) =
    let st = ncsToSteps ncs
     in ConReachC1 (CPC1Steps st) (eraseSteps sig ws e de st) (preserveSteps sig [] ws e (ECon d j ts ord xs kos es) de st)
conReachC1 sig ws d e j ts ord xs kos es de (CVNom e0 c0 cv0 ncs) =
    let st = ncsToSteps ncs
     in case nominalOperand (preserveSteps sig [] ws e (ECast e0 c0) de st) of
            CastOperand de0 -> case conReachC1 sig ws d e0 j ts ord xs kos es de0 cv0 of
                ConReachC1 p rs dv -> ConReachC1 (CPC1Cast st p) (starTrans (eraseSteps sig ws e de st) rs) dv
conReachC1 sig ws d e j ts ord xs kos es de (CVRep e0 r0 cv0 ncs) =
    let st = ncsToSteps ncs
     in case representationalOperand (preserveSteps sig [] ws e (ECastR e0 r0) de st) of
            CastOperand de0 -> case conReachC1 sig ws d e0 j ts ord xs kos es de0 cv0 of
                ConReachC1 p rs dv -> ConReachC1 (CPC1CastR st p) (starTrans (eraseSteps sig ws e de st) rs) dv

-- | Select the constructor's first-order field specification at a lookup.
foConsAtC1 :: FOCons sig rt ss ccs -> Lookup ccs j cs -> FOPosList sig rt ss cs
foConsAtC1 (FOConsCons fp _) LHere = fp
foConsAtC1 (FOConsCons _ rest) (LThere l) = foConsAtC1 rest l
foConsAtC1 FOConsNil l = case l of {}

-- | Observe a closed source term and a runtime term from their binary relation.
observeBinaryRel ::
    forall s t r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (e :: Expr) ->
    FirstOrder sig rt s ->
    HasType sig [] e t ->
    RelE0 sig rt s e r ->
    ObservedR sig e r
observeBinaryRel _ _ _ _ FOPrim _ rel = case rel of
    RelPrim (Is l) _ (SVBare st) rst -> ObservedR (OLit l) (SObsLit st) (RObsLit rst)
    RelPrim (Is l) _ (SVCast _ st) rst -> ObservedR (OLit l) (SObsCastR st (SObsLit StarRefl)) (RObsLit rst)
observeBinaryRel _ _ _ _ FOMatch _ rel = case rel of
    RelMatch (Is m) (SVBare st) rst -> ObservedR (OCon Zero (matchFlagTag m) []) (SObsMatch st) (RObsCon rst RObsNil)
    RelMatch (Is m) (SVCast _ st) rst -> ObservedR (OCon Zero (matchFlagTag m) []) (SObsCastR st (SObsMatch StarRefl)) (RObsCon rst RObsNil)
observeBinaryRel sig rt ws e (FOCon (Is d) fc) de rel = observeMuC1 sig rt ws d e fc de rel

-- | Observe a closed datatype value and its runtime term from 'MuDataE'.
observeMuC1 ::
    forall ss codes t r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    FOCons sig rt ss codes ->
    HasType sig [] e t ->
    MuDataE sig rt d (RelE0List sig rt ss) codes e r ->
    ObservedR sig e r
observeMuC1 sig rt ws d e fc de (MkMuDataE j ts ord xs kos es _ _ lcode cv rst _ ifields) =
    case conReachC1 sig ws d e j ts ord xs kos es de cv of
        ConReachC1 path _ dcon -> case dcon of
            TyCon _ _ _ slotsOk -> case observeFieldsC1 sig rt ws d es fc ifields (foConsAtC1 fc lcode) (slotsTypesC1 slotsOk) of
                ObservedListR os sobs robs -> ObservedR (OCon (Succ d) j os) (pathSObsC1 path sobs) (RObsCon rst robs)

-- | Observe constructor fields from 'InterpFieldsE'.
observeFieldsC1 ::
    forall ss codes cs rs.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (es :: List Expr) ->
    FOCons sig rt ss codes ->
    InterpFieldsE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) cs es rs ->
    FOPosList sig rt ss cs ->
    FieldTypesC1 sig es ->
    ObservedListR sig es rs
observeFieldsC1 _ _ _ _ [] _ IFNilE _ _ = ObservedListR [] SObsNil RObsNil
observeFieldsC1 sig rt ws d (e : es) fc (IFConsE ip ifs) (FOPosCons fp fps) (FTC1Cons de dts) =
    case observePosC1 sig rt ws d e fc fp de ip of
        ObservedR o so ro -> case observeFieldsC1 sig rt ws d es fc ifs fps dts of
            ObservedListR os sos ros -> ObservedListR (o : os) (SObsCons so sos) (RObsCons ro ros)

-- | Observe a single field from 'InterpPosE'.
observePosC1 ::
    forall ss codes c t r.
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    foreach (d :: Nat) (e :: Expr) ->
    FOCons sig rt ss codes ->
    FOPos sig rt ss c ->
    HasType sig [] e t ->
    InterpPosE sig (RelE0List sig rt ss) (MuDataE sig rt d (RelE0List sig rt ss) codes) c e r ->
    ObservedR sig e r
observePosC1 sig rt ws d e fc FOPSelf de (IPSelfE md) = observeMuC1 sig rt ws d e fc de md
observePosC1 sig rt ws _ e _ (FOPBase l fo) de (IPBaseE _ rel) = case atRelE0List @sig @rt l of
    PredReflE -> observeBinaryRel sig rt ws e fo de rel

-- | Closed Pass C1 observation output with zero 'C1Mismatch'.
type PassC1Obs :: Sig -> Expr -> Type
data PassC1Obs sig e where
    PassC1Obs ::
        forall sig e r.
        Is r ->
        ProofErased sig e r ->
        Either Unit (ObservedR sig e r) ->
        PassC1Obs sig e

-- | Unconditional closed Pass C1 observation output on a fix-free term.
type PassC1ObsOk :: Sig -> Expr -> Type
data PassC1ObsOk sig e where
    PassC1ObsOk ::
        forall sig e r.
        Is r ->
        ProofErased sig e r ->
        ObservedR sig e r ->
        PassC1ObsOk sig e

-- | Open Pass C1 erasure output: erases once and validates every first-order closing substitution.
type OpenPassC1ObsOk :: Sig -> RoleTable -> List Entry -> Expr -> Ty -> Type
data OpenPassC1ObsOk sig rt g e a where
    OpenPassC1ObsOk ::
        forall sig rt g e a r.
        Is r ->
        ProofErased sig e r ->
        ( foreach (sl :: SubList) (rl :: List RTerm) ->
          RelSub sig rt g sl rl ->
          FirstOrder sig rt (skel0 sig rt (actTyAt Zero Zero sl a)) ->
          ObservedR sig (actEAt Zero Zero sl e) (psubstR Zero rl r)
        ) ->
        OpenPassC1ObsOk sig rt g e a

-- | Closed Pass C1 erasure soundness with 'C1Mismatch' eliminated by construction.
eraseSoundPassC1 ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (a :: Ty) ->
    FirstOrder sig rt (skel0 sig rt a) ->
    LogicalHasType sig [] L0 e a ->
    PassC1Obs sig e
eraseSoundPassC1 sig rt ws ls lr e a fo de =
    case passC1FundE sig rt ws ls lr [] e a de of
        PassC1Fund0 (Is r) pe mf ->
            PassC1Obs
                (Is r)
                pe
                ( case mf of
                    Left () -> Left ()
                    Right (FundE f) -> case psubstRNil Zero r of
                        Refl -> Right (observeBinaryRel sig rt ws e fo (logicalToHasType sig de) (f SLNil [] RSubNil))
                )

-- | Unconditional closed Pass C1 erasure soundness on any fix-free logical term.
eraseSoundPassC1FixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (e :: Expr) (a :: Ty) ->
    FixFree e ->
    FirstOrder sig rt (skel0 sig rt a) ->
    LogicalHasType sig [] L0 e a ->
    PassC1ObsOk sig e
eraseSoundPassC1FixFree sig rt ws ls lr e a ff fo de =
    case passC1FundEFixFree sig rt ws ls lr [] e a ff de of
        PassC1Fund0Ok (Is r) pe (FundE f) -> case psubstRNil Zero r of
            Refl -> PassC1ObsOk (Is r) pe (observeBinaryRel sig rt ws e fo (logicalToHasType sig de) (f SLNil [] RSubNil))

-- | Open Pass C1 erasure soundness: erases an open fix-free derivation once and proves first-order observation agreement under every closing 'RelSub'.
openEraseSoundPassC1FixFree ::
    foreach (sig :: Sig) (rt :: RoleTable) ->
    WfSig sig ->
    LogicalSig sig ->
    LeastRoles sig rt ->
    foreach (g :: List Entry) (e :: Expr) (a :: Ty) ->
    FixFree e ->
    LogicalHasType sig g L0 e a ->
    OpenPassC1ObsOk sig rt g e a
openEraseSoundPassC1FixFree sig rt ws ls lr g e a ff de =
    case passC1FundEFixFree sig rt ws ls lr g e a ff de of
        PassC1Fund0Ok (Is r) pe (FundE f) ->
            OpenPassC1ObsOk
                (Is r)
                pe
                ( \sl rl rs fo ->
                    observeBinaryRel
                        sig
                        rt
                        ws
                        (actEAt Zero Zero sl e)
                        fo
                        (hasTypeSubstList sig [] g sl [] e (relSubToSubOk rs) (logicalToHasType sig de))
                        (f sl rl rs)
                )

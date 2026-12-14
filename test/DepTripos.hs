{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime verification tests for hyperdoctrines, localic triposes, and the
PCA realizability tripos @P_A@ over @CombTerm@, @{S, K}@, and Barker's Iota.
-}
module DepTripos (
    triposTests,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (iotaIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Lowering.Dependent (skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Tripos.Dependent
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Topos.Limits.Dependent (
    SatPred (..),
    satPredIntro,
 )
import Data.Realizability.Tripos.Dependent
import Data.Type.Equality.Dependent (Inspect (..), Matchability (Matchable), (:~:) (Refl))
import Data.Void (Void)

-- ---------------------------------------------------------------------------
-- 1. Generic Heyting prealgebra and tripos smoke harnesses
-- ---------------------------------------------------------------------------

-- | Verify core Heyting prealgebra laws on any tripos fiber.
checkTriposFiberLaws ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {okI :: i %Matchable -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {r :: TPred prop i}.
    AllOk (i %Matchable -> Type) okI ->
    AllOk (TPred prop i) p ->
    AllOk (TPred prop i) q ->
    AllOk (TPred prop i) r ->
    Tripos prop ent meetR impR reidxR exR allR tr ->
    Bool
checkTriposFiberLaws _ op oq or' tp =
    let hp = trFiber tp @i @okI
     in case (hpTop hp, hpBot hp) of
            (MkSomeTop oTop isTop, MkSomeBot oBot isBot) ->
                case (hpMeet hp op oq, hpJoin hp op oq, hpJoin hp oq or') of
                    (MkSomeMeet oMpq _ isMpq, MkSomeJoin oJpq isJpq, MkSomeJoin oJqr isJqr) ->
                        case (hpImp hp op oBot, hpImp hp oq oBot, hpImp hp oJpq oBot, hpImp hp oMpq oBot) of
                            (MkSomeImp oNp rNp, MkSomeImp oNq rNq, MkSomeImp oNj rNj, MkSomeImp oNm rNm) ->
                                let isNp = hpImpSpec hp rNp
                                    isNq = hpImpSpec hp rNq
                                    isNj = hpImpSpec hp rNj
                                    isNm = hpImpSpec hp rNm
                                 in case (hpImp hp oNp oBot, hpMeet hp oNp oNq, hpJoin hp oNp oNq) of
                                        (MkSomeImp oNnp rNnp, MkSomeMeet oMnpq _ isMnpq, MkSomeJoin _ isJnpq) ->
                                            let isNnp = hpImpSpec hp rNnp
                                             in case hpImp hp oNnp oBot of
                                                    MkSomeImp oNnnp rNnnp ->
                                                        let isNnnp = hpImpSpec hp rNnnp
                                                            _topUniq = topUnique oTop oTop isTop isTop
                                                            _botUniq = botUnique oBot oBot isBot isBot
                                                            _dneI = hpDoubleNegIntro hp op oNp isNp isNnp
                                                            _triple = hpTripleNeg hp op oNp oNnp oNnnp isNp isNnp isNnnp
                                                            _deM1 = hpDeMorganOr hp oBot op oq oJpq oNj oMnpq isJpq isNj isNp isNq isMnpq
                                                            _deM2 = hpDeMorganAndWeak hp oMpq oNm oNp oNq isMpq isNm isNp isNq isJnpq
                                                         in case (hpMeet hp op oJqr, hpMeet hp op or') of
                                                                (MkSomeMeet oMLhs _ isMLhs, MkSomeMeet oMpr _ isMpr) ->
                                                                    case hpJoin hp oMpq oMpr of
                                                                        MkSomeJoin oJRhs isJRhs ->
                                                                            case hpMeetDistributesOverJoin hp op oq or' oMLhs oMpq oMpr oJRhs isJqr isMLhs isMpq isMpr isJRhs of
                                                                                MkPreEquiv _ _ -> True

-- | Verify reindexing, Beck-Chevalley, Frobenius, and generic predicate laws on any tripos.
checkTriposHyperdoctrineLaws ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {phi :: TPred prop (TriPair TriUnit TriUnit)}
        {psi :: TPred prop TriUnit}.
    AllOk (TPred prop (TriPair TriUnit TriUnit)) phi ->
    AllOk (TPred prop TriUnit) psi ->
    Tripos prop ent meetR impR reidxR exR allR tr ->
    Bool
checkTriposHyperdoctrineLaws oPhi oPsi tp =
    let okPair = fstSetFun @TriUnit @TriUnit @UnitOk @UnitOk
        bangU = bangSetFun @TriUnit @UnitOk
        pb = canonicalSetPullback bangU bangU
        hpPair = trFiber tp @(TriPair TriUnit TriUnit) @(PairOk TriUnit TriUnit UnitOk UnitOk)
        hpUnit = trFiber tp @TriUnit @UnitOk
     in case trReidxTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PairOk TriUnit TriUnit UnitOk UnitOk) @UnitOk @(FstRel TriUnit TriUnit) @psi okPair of
            MkSomeTriposPred @fPsi rPsi ->
                case hpMeet hpPair (allOk @fPsi) oPhi of
                    MkSomeMeet @mLhs _ _ isMLhs ->
                        case (trExistsTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PairOk TriUnit TriUnit UnitOk UnitOk) @UnitOk @(FstRel TriUnit TriUnit) @mLhs okPair, trExistsTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PairOk TriUnit TriUnit UnitOk UnitOk) @UnitOk @(FstRel TriUnit TriUnit) @phi okPair) of
                            (MkSomeTriposPred eLhs, MkSomeTriposPred @exPhi ePhi) ->
                                case hpMeet hpUnit oPsi (allOk @exPhi) of
                                    MkSomeMeet _ _ isRhs ->
                                        case triposFrobenius tp okPair rPsi isMLhs eLhs ePhi isRhs of
                                            MkPreEquiv _ _ ->
                                                case (trReidxTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PbOk TriUnit TriUnit TriUnit UnitOk UnitOk (BangRel TriUnit) (BangRel TriUnit)) @UnitOk @(FstRel TriUnit TriUnit) @psi (spP1 pb), trExistsTot tp @TriUnit @TriUnit @UnitOk @UnitOk @(BangRel TriUnit) @psi bangU, trForallTot tp @TriUnit @TriUnit @UnitOk @UnitOk @(BangRel TriUnit) @psi bangU) of
                                                    (MkSomeTriposPred @p1Psi rP1, MkSomeTriposPred @exPsi eBang, MkSomeTriposPred @allPsi aBang) ->
                                                        case (trExistsTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PbOk TriUnit TriUnit TriUnit UnitOk UnitOk (BangRel TriUnit) (BangRel TriUnit)) @UnitOk @(SndRel TriUnit TriUnit) @p1Psi (spP2 pb), trReidxTot tp @TriUnit @TriUnit @UnitOk @UnitOk @(BangRel TriUnit) @exPsi bangU, trForallTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PbOk TriUnit TriUnit TriUnit UnitOk UnitOk (BangRel TriUnit) (BangRel TriUnit)) @UnitOk @(SndRel TriUnit TriUnit) @p1Psi (spP2 pb), trReidxTot tp @TriUnit @TriUnit @UnitOk @UnitOk @(BangRel TriUnit) @allPsi bangU) of
                                                            (MkSomeTriposPred eP2, MkSomeTriposPred rGEx, MkSomeTriposPred aP2, MkSomeTriposPred rGAll) ->
                                                                case (trBCExists tp pb rP1 eP2 eBang rGEx, trBCForall tp pb rP1 aP2 aBang rGAll) of
                                                                    (MkPreEquiv _ _, MkPreEquiv _ _) ->
                                                                        case trReidxTot tp @TriUnit @prop @UnitOk @(AllOk prop) @(ChiRel prop TriUnit psi) @tr (chiSetFun @prop @TriUnit @UnitOk @psi) of
                                                                            MkSomeTriposPred rChi ->
                                                                                case trGeneric tp rChi of
                                                                                    MkPreEquiv _ _ -> True

-- ---------------------------------------------------------------------------
-- 2. Localic triposes (Set, Sierpinski, Bool, Nat-chain)
-- ---------------------------------------------------------------------------

-- | Sample localic predicates over @TriUnit@ and @TriPair TriUnit TriUnit@.
data NatGeOne (u :: TriUnit) (n :: Nat) where
    MkNatGeOne :: forall {u :: TriUnit} {k :: Nat}. NatGeOne u (Succ k)

data PairAlways (w :: Type) (p :: TriPair TriUnit TriUnit) (u :: w) where
    MkPairAlways :: forall {w :: Type} {p :: TriPair TriUnit TriUnit} {u :: w}. PairAlways w p u

testSetPropTripos :: Bool
testSetPropTripos =
    let _pa :: PairAlways TriUnit (MkTriPair MkTriUnit MkTriUnit) MkTriUnit
        _pa = MkPairAlways
     in checkTriposFiberLaws (allOk @UnitOk) (allOk @(LocTop TriUnit TriUnit)) (allOk @(LocBot TriUnit TriUnit)) (allOk @(LocTop TriUnit TriUnit)) setPropTripos
            && checkTriposHyperdoctrineLaws (allOk @(PairAlways TriUnit)) (allOk @(LocTop TriUnit TriUnit)) setPropTripos

testSierpinskiTripos :: Bool
testSierpinskiTripos =
    let _notBool ::
            LocEnt
                Bool
                BoolLE
                TriUnit
                UnitOk
                (LocImp Bool BoolLE TriUnit (LocImp Bool BoolLE TriUnit SierpMid (LocBot Bool TriUnit)) (LocBot Bool TriUnit))
                SierpMid ->
            Void
        _notBool = sierpinskiNotBoolean
     in checkTriposFiberLaws (allOk @UnitOk) (allOk @SierpMid) (allOk @(LocTop Bool TriUnit)) (allOk @(LocBot Bool TriUnit)) sierpinskiTripos
            && checkTriposHyperdoctrineLaws (allOk @(PairAlways Bool)) (allOk @SierpMid) sierpinskiTripos

testBoolAndNatChainTriposes :: Bool
testBoolAndNatChainTriposes =
    let _ng :: NatGeOne MkTriUnit (Succ Zero)
        _ng = MkNatGeOne
     in checkTriposFiberLaws (allOk @UnitOk) (allOk @SierpMid) (allOk @(LocTop Bool TriUnit)) (allOk @(LocBot Bool TriUnit)) boolTripos
            && checkTriposHyperdoctrineLaws (allOk @(PairAlways Bool)) (allOk @SierpMid) boolTripos
            && checkTriposFiberLaws (allOk @UnitOk) (allOk @NatGeOne) (allOk @(LocTop Nat TriUnit)) (allOk @(LocBot Nat TriUnit)) natChainTripos
            && checkTriposHyperdoctrineLaws (allOk @(PairAlways Nat)) (allOk @NatGeOne) natChainTripos

-- ---------------------------------------------------------------------------
-- 3. PCA realizability triposes (CombTerm, {S, K}, Iota)
-- ---------------------------------------------------------------------------

-- | Witnessed equality predicate at a fixed combinator realizer @c@.
data EqCombPred (a :: Type) (c :: a) (u :: TriUnit) (r :: a) where
    MkEqCombPred :: forall {a :: Type} {c :: a} {u :: TriUnit}. EqCombPred a c u c

-- | Verify Church-boolean disjunction elimination runs at runtime on any PCA.
checkPCADisjRuntime ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkPCADisjRuntime k s ca =
    let hp = realizabilityHeytingPreorder @a @app @eqv @TriUnit @UnitOk k s ca
     in case (hpTop hp, hpJoin hp (allOk @(EqCombPred a k)) (allOk @(EqCombPred a s))) of
            (MkSomeTop oTop (MkIsTop uTop), MkSomeJoin _ (MkIsJoin (MkPEntails eInL hInL) (MkPEntails eInR hInR) ju)) ->
                case ju oTop (uTop (allOk @(EqCombPred a k))) (uTop (allOk @(EqCombPred a s))) of
                    MkPEntails _ hCase ->
                        case (caApply ca eInL k, caApply ca eInR s) of
                            (Reveal inLk Refl, Reveal inRs Refl) ->
                                let leftSat = hInL MkUnitOk k (satPredIntro ca k MkEqCombPred)
                                    rightSat = hInR MkUnitOk s (satPredIntro ca s MkEqCombPred)
                                 in case (hCase MkUnitOk inLk leftSat, hCase MkUnitOk inRs rightSat) of
                                        (MkSatPred _ _ _, MkSatPred _ _ _) -> True

testCombTermTripos :: Bool
testCombTermTripos =
    checkTriposFiberLaws (allOk @UnitOk) (allOk @(EqCombPred CombTerm (CComb CK))) (allOk @(EqCombPred CombTerm (CComb CS))) (allOk @(PTopPred CombTerm TriUnit)) combTermTripos
        && checkTriposHyperdoctrineLaws (allOk @(PTopPred CombTerm (TriPair TriUnit TriUnit))) (allOk @(EqCombPred CombTerm (CComb CK))) combTermTripos
        && checkPCADisjRuntime (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

testSKTripos :: Bool
testSKTripos =
    checkTriposFiberLaws (allOk @UnitOk) (allOk @(EqCombPred CombTerm (CComb CK))) (allOk @(EqCombPred CombTerm (CComb CS))) (allOk @(PTopPred CombTerm TriUnit)) skTripos
        && checkTriposHyperdoctrineLaws (allOk @(PTopPred CombTerm (TriPair TriUnit TriUnit))) (allOk @(EqCombPred CombTerm (CComb CK))) skTripos
        && checkPCADisjRuntime (CComb CK) (CComb CS) skIsCombinatoryAlgebra

testIotaTripos :: Bool
testIotaTripos =
    checkTriposFiberLaws (allOk @UnitOk) (allOk @(EqCombPred IotaTerm (iotaOp CK))) (allOk @(EqCombPred IotaTerm (iotaOp CS))) (allOk @(PTopPred IotaTerm TriUnit)) iotaTripos
        && checkTriposHyperdoctrineLaws (allOk @(PTopPred IotaTerm (TriPair TriUnit TriUnit))) (allOk @(EqCombPred IotaTerm (iotaOp CK))) iotaTripos
        && checkPCADisjRuntime (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | Exported test suite for hyperdoctrines and triposes.
triposTests :: [(String, Bool)]
triposTests =
    [ ("Set localic tripos (Heyting laws, Frobenius, Beck-Chevalley, generic predicate)", testSetPropTripos)
    , ("Sierpinski tripos (intuitionistic Heyting laws + non-Boolean DNE refutation)", testSierpinskiTripos)
    , ("Bool and Nat-chain localic triposes (all tripos laws)", testBoolAndNatChainTriposes)
    , ("PCA realizability tripos P_A over CombTerm (all tripos laws + Church-boolean disjunction)", testCombTermTripos)
    , ("PCA realizability tripos P_A over {S, K} (all tripos laws + Church-boolean disjunction)", testSKTripos)
    , ("PCA realizability tripos P_A over Barker's Iota (all tripos laws + Church-boolean disjunction)", testIotaTripos)
    ]

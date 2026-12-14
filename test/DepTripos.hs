{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Runtime verification tests for hyperdoctrines, localic triposes, the PCA
realizability tripos @P_A@, the tripos-to-topos construction @Set[P]@, the
equivalence @Set[P_A] ~= RT(A)@, the LCCC structure on @Set[P]@, the regular
LCCC subobject hyperdoctrine on 'NatLECat', the topos subobject tripos
@Sub_E@ with equivalence @E[Sub_E] ~= E@, and the unifying @Asm(A) <-> P_A <->
Set[P_A] ~= RT(A)@ bridge with the lowering geometric morphism.
-}
module DepTripos (
    triposTests,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (iotaIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Lowering.Dependent (skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Adjunction.Dependent (NatLECat (..))
import Data.Category.Dependent (PreorderMor (..))
import Data.Category.Tripos.Dependent
import Data.Category.Tripos.FromLCCC.Dependent
import Data.Category.Tripos.LCCC.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp (..))
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), Nat (..))
import Data.Nat.Order.Dependent (leRefl)
import Data.Realizability.Assembly.Dependent (selfAssembly)
import Data.Realizability.Assembly.LCCC.Dependent (
    AsmLCCC (..),
    AsmSliceIso (..),
    assemblyToAsmSet,
    idAsmSetMor,
 )
import Data.Realizability.Assembly.RegSub.Dependent (
    SubEntails (..),
    SubTop (..),
    paRefl,
    paToSubEntails,
    subToPAEntails,
 )
import Data.Realizability.Assembly.Tripos.Dependent
import Data.Realizability.Topos.Embed.Dependent (asmToRTObj)
import Data.Realizability.Topos.Limits.Dependent (
    RTIso (..),
    RTMorEq (..),
    RTSet (..),
    SatPred (..),
    compRT,
    idRT,
    rtMorEqRefl,
    satPredIntro,
 )
import Data.Realizability.Tripos.Dependent
import Data.Realizability.Tripos.Topos.Dependent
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

-- ---------------------------------------------------------------------------
-- 4. Tripos-to-topos Set[P]: subobject classifier Omega and power objects P(X)
-- ---------------------------------------------------------------------------

-- | Verify terminal, subobject classifier, and power-object universal laws on any @Set[P]@.
checkTriposToposRuntime ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}.
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    Bool
checkTriposToposRuntime topos =
    let tp = ttTripos topos
        pc = ttPowerCarrier topos
        hpUU = trFiber tp @(TriPair TriUnit TriUnit) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))
     in case hpTop hpUU of
            MkSomeTop @eq1 _ isTop1 ->
                let obj1 = ttTermObj topos isTop1
                    id1 = idTriMor tp obj1
                    id1Mono = MkTriIsMono $ \morU morV spU spV eqUV ->
                        triMorEqTrans tp (triMorEqSym (triIdLeft tp morU spU)) (triMorEqTrans tp eqUV (triIdLeft tp morV spV))
                 in case (triOmegaTot tp, trReidxTot tp @(TriPair TriUnit prop) @prop @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(AllOk prop) @(SndRel TriUnit prop) @tr (sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)), triBangTot tp @TriUnit @(AllOk TriUnit) @eq1) of
                        (MkSome5 omSp, MkSomeTriposPred @relTrue rTrue, MkSomeTriposPred @bang1 rBang1) ->
                            let _objOm = ttOmegaObj topos omSp
                                _morTrue = ttTrueMor topos isTop1 omSp rTrue
                             in case triChiTot tp @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1 of
                                    MkSome8 @_ @_ @_ @_ @_ @_ @_ @relChi chiSp ->
                                        let morChi = triChiMor tp omSp id1 chiSp
                                         in case (triCompTot tp @TriUnit @TriUnit @prop @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk prop) @eq1 @relChi, triCompTot tp @TriUnit @TriUnit @prop @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk prop) @bang1 @relTrue, triChiLiftTot tp @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1) of
                                                (MkSome4 spChiId, MkSome4 spTrueBang, MkSome4 @_ @_ @_ @relU liftSp) ->
                                                    case triCompTot tp @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @relU @eq1 of
                                                        MkSome4 spIdU ->
                                                            let sq = triChiSquare tp isTop1 omSp rTrue id1 chiSp rBang1 spChiId spTrueBang
                                                                morU = triChiPullback tp rTrue id1 id1Mono chiSp id1 spChiId spTrueBang sq liftSp
                                                                eqBeta = triChiBeta tp rTrue id1 id1Mono chiSp id1 spChiId spTrueBang sq liftSp spIdU
                                                                eqUniq =
                                                                    triChiUnique tp isTop1 omSp rTrue id1 chiSp morChi rBang1 spChiId spTrueBang sq $ \morH _ spCH spTK eqHK k ->
                                                                        case triChiLiftTot tp @_ @TriUnit @TriUnit @_ @(AllOk TriUnit) @(AllOk TriUnit) @_ @eq1 of
                                                                            MkSome4 liftH ->
                                                                                case triCompTot tp @_ @TriUnit @TriUnit @_ @(AllOk TriUnit) @(AllOk TriUnit) @_ @eq1 of
                                                                                    MkSome4 spMU ->
                                                                                        let uH = triChiPullback tp rTrue id1 id1Mono chiSp morH spCH spTK eqHK liftH
                                                                                            btH = triChiBeta tp rTrue id1 id1Mono chiSp morH spCH spTK eqHK liftH spMU
                                                                                         in k uH spMU btH
                                                             in withTriPowObj tp obj1 $ \powSp@(MkTriPowEqSpec _ _ _ _ _ _ _ _ _ _ _ _) ->
                                                                    let _objPow = ttPowObj topos powSp
                                                                     in case triProdObjTot tp @TriUnit @(TPred prop TriUnit) @(AllOk TriUnit) @(AllOk (TPred prop TriUnit)) @eq1 @_ of
                                                                            MkSome3 @_ @_ @eqProd prod1P ->
                                                                                case triSubObjTot tp @(TriPair TriUnit (TPred prop TriUnit)) @(PairOk TriUnit (TPred prop TriUnit) (AllOk TriUnit) (AllOk (TPred prop TriUnit))) @eqProd @_ of
                                                                                    MkSome2 subMem ->
                                                                                        let memIncl = triMemInclMor tp obj1 powSp prod1P subMem
                                                                                            memMono = triMemInclIsMono tp obj1 powSp prod1P subMem
                                                                                         in withTriLam tp $ \lamSp@(MkTriLamSpec _ _ _ _ rEv13' _ _ _) ->
                                                                                                let morLam =
                                                                                                        triLamMor
                                                                                                            tp
                                                                                                            pc
                                                                                                            obj1
                                                                                                            obj1
                                                                                                            powSp
                                                                                                            lamSp
                                                                                                            (tmStrictL id1)
                                                                                                            (tmExtL id1)
                                                                                                            (tmExtR id1)
                                                                                                    hpT = trFiber tp @(TriTriple TriUnit TriUnit (TPred prop TriUnit)) @(TripleOk TriUnit TriUnit (TPred prop TriUnit) (AllOk TriUnit) (AllOk TriUnit) (AllOk (TPred prop TriUnit)))
                                                                                                    p23T = proj23SetFun @TriUnit @TriUnit @(TPred prop TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk (TPred prop TriUnit))
                                                                                                    p12T = proj12SetFun @TriUnit @TriUnit @(TPred prop TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk (TPred prop TriUnit))
                                                                                                 in case trReidxTot tp @(TriTriple TriUnit TriUnit (TPred prop TriUnit)) @(TriPair TriUnit (TPred prop TriUnit)) @(TripleOk TriUnit TriUnit (TPred prop TriUnit) (AllOk TriUnit) (AllOk TriUnit) (AllOk (TPred prop TriUnit))) @(PairOk TriUnit (TPred prop TriUnit) (AllOk TriUnit) (AllOk (TPred prop TriUnit))) @(Proj23Rel TriUnit TriUnit (TPred prop TriUnit)) @_ p23T of
                                                                                                        MkSomeTriposPred @lam23 rLam23 ->
                                                                                                            case hpMeet hpT (allOk @lam23) (allOk @_) of
                                                                                                                MkSomeMeet @mLamEv _ mrLamEv _ ->
                                                                                                                    case trExistsTot tp @(TriTriple TriUnit TriUnit (TPred prop TriUnit)) @(TriPair TriUnit TriUnit) @(TripleOk TriUnit TriUnit (TPred prop TriUnit) (AllOk TriUnit) (AllOk TriUnit) (AllOk (TPred prop TriUnit))) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(Proj12Rel TriUnit TriUnit (TPred prop TriUnit)) @mLamEv p12T of
                                                                                                                        MkSomeTriposPred eEx ->
                                                                                                                            let eqPowBt = triPowBeta tp lamSp morLam (tmStrictR id1) rLam23 mrLamEv eEx
                                                                                                                                eqPowUq = triPowUnique tp powSp lamSp morLam morLam rLam23 mrLamEv eEx eqPowBt
                                                                                                                             in case (morU, eqBeta, eqUniq, memIncl, memMono, eqPowBt, eqPowUq, rEv13') of
                                                                                                                                    (MkTriMor _ _ _ _ _ _ _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkTriMor _ _ _ _ _ _ _ _, MkTriIsMono _, MkPreEquiv _ _, MkPreEquiv _ _, _) -> True

testTriposTopos :: Bool
testTriposTopos =
    checkTriposToposRuntime (triposToTopos sierpinskiTripos (localicPowerCarrier boolOrderPreorder))
        && checkTriposToposRuntime combTermTriposTopos

-- ---------------------------------------------------------------------------
-- 5. Equivalence Set[P_A] ~= RT(A) across CombTerm, {S, K}, and Iota
-- ---------------------------------------------------------------------------

-- | Verify full categorical equivalence @Set[P_A] ~= RT(A)@ for any PCA.
checkRTToposEquiv ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkRTToposEquiv k s ca =
    let tp = realizabilityTripos k s ca
        setX = asmToRTObj k s ca (selfAssembly ca)
        idX = idRT k s ca setX
        objFX = rtSetToTriObj k s ca setX
        morFId = rtMorToTriMor k s ca idX
        eqFId = rtToTriPreservesId k s ca
        setGFX = triObjToRTSet k s ca objFX
        morGFId = triMorToRTMor k s ca morFId
        eqGId = triToRTPreservesId k s ca
        unitIso = rtEquivUnit k s ca setX
        unitNat = rtEquivUnitNat k s ca idX
        eqFPr = rtToTriPreservesEq ca (rtMorEqRefl k s ca idX)
        eqFRf = rtToTriReflectsEq ca idX idX eqFPr
        eqGPr = triToRTPreservesEq ca (triMorEqRefl tp)
        eqGRf = triToRTReflectsEq eqGPr
     in case (triCompTot tp @_ @_ @_ @_ @_ @_ @_ @_, triCompTot tp @_ @_ @_ @_ @_ @_ @_ @_, triCompTot tp @_ @_ @_ @_ @_ @_ @_ @_, triCompTot tp @_ @_ @_ @_ @_ @_ @_ @_, triCompTot tp @_ @_ @_ @_ @_ @_ @_ @_, triCompTot tp @_ @_ @_ @_ @_ @_ @_ @_) of
            (MkSome4 spCompF, MkSome4 spCompG, MkSome4 spGFX, MkSome4 spFGX, MkSome4 spNatL, MkSome4 spNatR) ->
                let eqFComp = rtToTriPreservesComp k s ca idX idX spCompF
                    eqGComp = triToRTPreservesComp k s ca spCompG
                    counitIso = rtEquivCounit k s ca objFX spGFX spFGX
                    counitNat = rtEquivCounitNat k s ca morFId spGFX spFGX spGFX spFGX spNatL spNatR
                    _compRTCheck = compRT k s ca idX idX
                 in case (setGFX, morGFId, eqFId, eqGId, eqFComp, eqGComp, eqFRf, eqGRf, unitIso, unitNat, counitIso, counitNat) of
                        (MkRTSet _ _ _ _ _, _, MkPreEquiv _ _, MkRTMorEq _ _ _ _, MkPreEquiv _ _, MkRTMorEq _ _ _ _, MkRTMorEq _ _ _ _, MkPreEquiv _ _, MkRTIso _ _ _ _, MkRTMorEq _ _ _ _, MkTriIso _ _ _ _ _ _, MkPreEquiv _ _) -> True

testRealizabilityTriposToposEquiv :: Bool
testRealizabilityTriposToposEquiv =
    case (combTermTriposTopos, skTriposTopos, iotaTriposTopos) of
        (MkTriposTopos _ _ _ _ _ _ _ _, MkTriposTopos _ _ _ _ _ _ _ _, MkTriposTopos _ _ _ _ _ _ _ _) ->
            checkRTToposEquiv (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
                && checkRTToposEquiv (CComb CK) (CComb CS) skIsCombinatoryAlgebra
                && checkRTToposEquiv (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- ---------------------------------------------------------------------------
-- 6. LCCC structure on Set[P]: slices, Sigma_f -| f* -| Pi_f, exponentials
-- ---------------------------------------------------------------------------

-- | Verify slice category, @Sigma_f -| f*@, @f* -| Pi_f@, and exponentials on @Set[P]@.
checkTriposLCCCRuntime ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}.
    TriposLCCC prop ent meetR impR reidxR exR allR tr curryR ->
    Bool
checkTriposLCCCRuntime lccc =
    let topos = tlTopos lccc
        tp = ttTripos topos
        pc = ttPowerCarrier topos
        hpUU = trFiber tp @(TriPair TriUnit TriUnit) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))
     in case hpTop hpUU of
            MkSomeTop @eq1 _ isTop1 ->
                let obj1 = ttTermObj topos isTop1
                    id1 = idTriMor tp obj1
                    slId1 = tlSliceId lccc id1
                 in case (triCompTot tp @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1, triProdObjTot tp @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1, triFstTot tp @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1, triSndTot tp @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1) of
                        (MkSome4 @_ @_ @_ @fp spFP, MkSome3 @_ @_ @eq11 prod11, MkSome3 @_ @_ @fst11 fstSp11, MkSome3 @_ @_ @snd11 sndSp11) ->
                            let slComp = tlSliceComp lccc id1 slId1 slId1 spFP
                                eqSlIdL = triSliceIdLeft tp slId1 spFP
                                eqSlIdR = triSliceIdRight tp slId1 spFP
                                _sigObj = tlSigmaObj lccc id1 id1 spFP
                             in case (triCompTot tp @(TriPair TriUnit TriUnit) @TriUnit @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @(AllOk TriUnit) @fst11 @eq1, triCompTot tp @(TriPair TriUnit TriUnit) @TriUnit @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @(AllOk TriUnit) @snd11 @eq1) of
                                    (MkSome4 @_ @_ @_ @fFst spFFst, MkSome4 @_ @_ @_ @qSnd spQSnd) ->
                                        case triEqObjTot tp @(TriPair TriUnit TriUnit) @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @eq11 @fFst @qSnd of
                                            MkSome4 @_ @_ @_ @eqPb eqSpPb ->
                                                let _pbObj = tlPullObj lccc id1 id1 prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb
                                                 in case (triCompTot tp @(TriPair TriUnit TriUnit) @(TriPair TriUnit TriUnit) @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @eqPb @fst11, triCompTot tp @(TriPair TriUnit TriUnit) @(TriPair TriUnit TriUnit) @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @eqPb @snd11) of
                                                        (MkSome4 @_ @_ @_ @p1 spP1, MkSome4 @_ @_ @_ @p2 spP2) ->
                                                            let slG :: TriSliceMor prop ent meetR reidxR exR TriUnit (AllOk TriUnit) eq1 TriUnit (AllOk TriUnit) eq1 fp TriUnit (AllOk TriUnit) eq1 eq1 eq1
                                                                slG = MkTriSliceMor id1 (\sp -> triMorEqTrans tp (triIdLeft tp id1 sp) (triMorEqSym (triIdLeft tp id1 spFP)))
                                                             in case (triPairMorTot tp @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1, triCompTot tp @(TriPair TriUnit TriUnit) @TriUnit @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @(AllOk TriUnit) @p1 @eq1, triCompTot tp @(TriPair TriUnit TriUnit) @TriUnit @TriUnit @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @(AllOk TriUnit) @p2 @eq1) of
                                                                    (MkSome3 @_ @_ @relPG pairPG, MkSome4 spFP1, MkSome4 spQP2) ->
                                                                        case triCompTot tp @TriUnit @(TriPair TriUnit TriUnit) @TriUnit @(AllOk TriUnit) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @relPG @p2 of
                                                                            MkSome4 @_ @_ @_ @p2pg spP2PG ->
                                                                                case triPairMorTot tp @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @p2pg of
                                                                                    MkSome3 pairP2PG ->
                                                                                        let slFwd = triSigmaPullFwd tp id1 id1 id1 spFP prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1 slG pairPG
                                                                                            slBwd = triSigmaPullBwd tp id1 id1 spFP prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1 spP2 slFwd spP2PG
                                                                                            eqSigL = triSigmaPullRoundTripL tp id1 id1 id1 spFP prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP2 slG pairPG spP2PG
                                                                                            eqSigR = triSigmaPullRoundTripR tp id1 id1 id1 spFP prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1 spP2 slFwd spP2PG pairP2PG
                                                                                            obj11 = triProdObj tp obj1 obj1 prod11
                                                                                            p1Mor = triPbP1Mor tp id1 id1 prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1
                                                                                            p2Mor = triPbP2Mor tp id1 id1 prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP2
                                                                                            slH = MkTriSliceMor p2Mor (\sp -> triMorEqTrans tp (triCompCong tp sp spQP2 (triMorEqRefl tp) (triMorEqRefl tp)) (triMorEqTrans tp (triMorEqSym (triPbSquare tp id1 id1 prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1 spP2 spFP1 spQP2)) (triIdLeft tp p1Mor spFP1)))
                                                                                         in withTriPowObj tp obj11 $ \powSp@(MkTriPowEqSpec _ _ _ _ _ _ _ _ _ _ _ _) ->
                                                                                                case (triProdObjTot tp @TriUnit @(TPred prop (TriPair TriUnit TriUnit)) @(AllOk TriUnit) @(AllOk (TPred prop (TriPair TriUnit TriUnit))) @eq1 @_, triFstTot tp @TriUnit @(TPred prop (TriPair TriUnit TriUnit)) @(AllOk TriUnit) @(AllOk (TPred prop (TriPair TriUnit TriUnit))) @eq1 @_, triSndTot tp @TriUnit @(TPred prop (TriPair TriUnit TriUnit)) @(AllOk TriUnit) @(AllOk (TPred prop (TriPair TriUnit TriUnit))) @eq1 @_) of
                                                                                                    (MkSome3 @_ @_ @eqBP prodBP, MkSome3 @_ @_ @fstBP fstSpBP, MkSome3 @_ @_ @sndBP sndSpBP) ->
                                                                                                        withTriPiSec tp $ \secSp ->
                                                                                                            case triSubObjTot tp @(TriPair TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(PairOk TriUnit (TPred prop (TriPair TriUnit TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @eqBP @_ of
                                                                                                                MkSome2 @_ @eqPi subSp ->
                                                                                                                    case triCompTot tp @(TriPair TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(TriPair TriUnit (TPred prop (TriPair TriUnit TriUnit))) @TriUnit @(PairOk TriUnit (TPred prop (TriPair TriUnit TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @(PairOk TriUnit (TPred prop (TriPair TriUnit TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @(AllOk TriUnit) @eqPi @fstBP of
                                                                                                                        MkSome4 spProj ->
                                                                                                                            let objPi = tlPiObj lccc id1 id1 prod11 powSp prodBP secSp subSp
                                                                                                                                piIncl = triPiInclMor tp id1 id1 prod11 powSp prodBP secSp subSp
                                                                                                                                piMono = triPiInclIsMono tp id1 id1 prod11 powSp prodBP secSp subSp
                                                                                                                                piProj = triPiProjMor tp id1 id1 prod11 powSp prodBP fstSpBP secSp subSp spProj
                                                                                                                             in case trReidxTot tp @(TriPair (TriPair TriUnit TriUnit) TriUnit) @(TriPair (TriPair TriUnit TriUnit) TriUnit) @(PairOk (TriPair TriUnit TriUnit) TriUnit (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit)) @(PairOk (TriPair TriUnit TriUnit) TriUnit (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit)) @(ACWRel TriUnit TriUnit TriUnit) @p2 (acwSetFun @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit)) of
                                                                                                                                    MkSomeTriposPred rHSwap ->
                                                                                                                                        withTriLam tp $ \lamSp@(MkTriLamSpec _ _ _ _ rEv13' _ _ _) ->
                                                                                                                                            case triPairMorTot tp @TriUnit @TriUnit @(TPred prop (TriPair TriUnit TriUnit)) @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk (TPred prop (TriPair TriUnit TriUnit))) @eq1 @_ of
                                                                                                                                                MkSome3 @_ @_ @relK pairK ->
                                                                                                                                                    let slPiFwd = triPullPiFwd tp pc id1 id1 id1 prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1 prod11 powSp prodBP fstSpBP secSp subSp spProj slH rHSwap lamSp pairK
                                                                                                                                                     in case triCompTot tp @TriUnit @(TriPair TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(TPred prop (TriPair TriUnit TriUnit)) @(AllOk TriUnit) @(PairOk TriUnit (TPred prop (TriPair TriUnit TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @(AllOk (TPred prop (TriPair TriUnit TriUnit))) @relK @sndBP of
                                                                                                                                                            MkSome4 @_ @_ @_ @relK2 spK2 ->
                                                                                                                                                                let hpACWS = trFiber tp @(TriTriple (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(TripleOk (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit)) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit))))
                                                                                                                                                                 in case trReidxTot tp @(TriTriple (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(TriPair TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(TripleOk (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit)) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @(PairOk TriUnit (TPred prop (TriPair TriUnit TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @(Proj23Rel (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit))) @relK2 (proj23SetFun @(TriPair TriUnit TriUnit) @TriUnit @(TPred prop (TriPair TriUnit TriUnit)) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @(AllOk (TPred prop (TriPair TriUnit TriUnit)))) of
                                                                                                                                                                        MkSomeTriposPred @k23 rK23 ->
                                                                                                                                                                            case hpMeet hpACWS (allOk @k23) (allOk @_) of
                                                                                                                                                                                MkSomeMeet @mKEv _ mrKEv _ ->
                                                                                                                                                                                    case trExistsTot tp @(TriTriple (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit))) @(TriPair (TriPair TriUnit TriUnit) TriUnit) @(TripleOk (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit)) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit) (AllOk (TPred prop (TriPair TriUnit TriUnit)))) @(PairOk (TriPair TriUnit TriUnit) TriUnit (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit)) @(Proj12Rel (TriPair TriUnit TriUnit) TriUnit (TPred prop (TriPair TriUnit TriUnit))) @mKEv (proj12SetFun @(TriPair TriUnit TriUnit) @TriUnit @(TPred prop (TriPair TriUnit TriUnit)) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) @(AllOk TriUnit) @(AllOk (TPred prop (TriPair TriUnit TriUnit)))) of
                                                                                                                                                                                        MkSomeTriposPred @exKEv eKEv ->
                                                                                                                                                                                            case trReidxTot tp @(TriPair (TriPair TriUnit TriUnit) TriUnit) @(TriPair (TriPair TriUnit TriUnit) TriUnit) @(PairOk (TriPair TriUnit TriUnit) TriUnit (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit)) @(PairOk (TriPair TriUnit TriUnit) TriUnit (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit)) (AllOk TriUnit)) @(AWCRel TriUnit TriUnit TriUnit) @exKEv (awcSetFun @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit)) of
                                                                                                                                                                                                MkSomeTriposPred rUn ->
                                                                                                                                                                                                    let slPiBwd = triPullPiBwd tp id1 id1 id1 prod11 fstSp11 sndSp11 spFFst spQSnd eqSpPb spP1 prod11 powSp prodBP fstSpBP sndSpBP secSp subSp spProj slPiFwd spK2 rK23 rEv13' mrKEv eKEv rUn
                                                                                                                                                                                                        eqPiL = triPullPiRoundTripL tp pc id1 id1 id1 prod11 eqSpPb prod11 powSp prodBP sndSpBP p2Mor rHSwap lamSp pairK spK2 rK23 mrKEv eKEv rUn
                                                                                                                                                                                                     in case (slComp, eqSlIdL, eqSlIdR, slBwd, eqSigL, eqSigR, objPi, piIncl, piMono, piProj, slPiBwd, eqPiL) of
                                                                                                                                                                                                            (MkTriSliceMor _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkTriSliceMor _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkTriObj _ _, MkTriMor _ _ _ _ _ _ _ _, MkTriIsMono _, MkTriMor _ _ _ _ _ _ _ _, MkTriSliceMor _ _, MkPreEquiv _ _) -> True

testTriposLCCC :: Bool
testTriposLCCC =
    checkTriposLCCCRuntime (triposToLCCC sierpinskiTripos (localicPowerCarrier boolOrderPreorder))
        && checkTriposLCCCRuntime (triposToLCCC combTermTripos (realizabilityPowerCarrier (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra))

-- ---------------------------------------------------------------------------
-- 7. Regular LCCC -> Hyperdoctrine (natLCCC -> natLCCCHyperdoctrine)
-- ---------------------------------------------------------------------------

-- | Verify the subobject hyperdoctrine derived directly from 'natLCCC' on concrete @Nat@ values.
testNatLCCCHyperdoctrine :: Bool
testNatLCCCHyperdoctrine =
    let hd = natLCCCHyperdoctrine
        arr13 :: NatLECat (Succ Zero) (Succ (Succ (Succ Zero)))
        arr13 = MkNatLECat (Succ Zero) (Succ (Succ (Succ Zero))) (PreStep (LESucc LEZero))
        arr23 :: NatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero)))
        arr23 = MkNatLECat (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) (PreStep (LESucc (LESucc LEZero)))
        arr12 :: NatLECat (Succ Zero) (Succ (Succ Zero))
        arr12 = MkNatLECat (Succ Zero) (Succ (Succ Zero)) (PreStep (LESucc LEZero))
        arr22 :: NatLECat (Succ (Succ Zero)) (Succ (Succ Zero))
        arr22 = MkNatLECat (Succ (Succ Zero)) (Succ (Succ Zero)) PreId
        okN1 :: Inspect (Succ Zero)
        okN1 = Reveal (Succ Zero) Refl
        okN2 :: Inspect (Succ (Succ Zero))
        okN2 = Reveal (Succ (Succ Zero)) Refl
        okN3 :: Inspect (Succ (Succ (Succ Zero)))
        okN3 = Reveal (Succ (Succ (Succ Zero))) Refl
     in case (MkNatHomOk (Reveal arr23 Refl), MkNatHomOk (Reveal arr22 Refl), MkSliceObjOk okN1 (Reveal arr13 Refl), MkSliceObjOk okN2 (Reveal arr23 Refl), MkSliceObjOk okN1 (Reveal arr12 Refl)) of
            (okF23, okF22, sub1Over3, sub2Over3, sub1Over2) ->
                let hp3 = hdFiber hd okN3
                 in case (hpTop hp3, hpBot hp3, hpMeet hp3 sub1Over3 sub2Over3, hpJoin hp3 sub1Over3 sub2Over3, hpImp hp3 sub2Over3 sub1Over3) of
                        (MkSomeTop oTop _, MkSomeBot oBot _, MkSomeMeet oMeet mr12 isM12, MkSomeJoin oJoin isJ12, MkSomeImp oImp ir21) ->
                            let isImp21 = hpImpSpec hp3 ir21
                             in case (hpImp hp3 sub1Over3 oBot, hpMeet hp3 oMeet oJoin) of
                                    (MkSomeImp oNeg1 rNeg1, MkSomeMeet _ _ _) ->
                                        case hpImp hp3 oNeg1 oBot of
                                            MkSomeImp _ rNNeg1 ->
                                                let dne = hpDoubleNegIntro hp3 sub1Over3 oNeg1 (hpImpSpec hp3 rNeg1) (hpImpSpec hp3 rNNeg1)
                                                 in case (hdReidxTot hd okN2 okN3 okF23 sub1Over3, hdReidxTot hd okN2 okN3 okF23 sub2Over3, hdReidxTot hd okN2 okN3 okF23 oImp, hdExistsTot hd okN2 okN3 okF23 sub1Over2, hdForallTot hd okN2 okN3 okF23 sub1Over2) of
                                                        (MkSomeCatPred _ rPull1, MkSomeCatPred _ rPull2, MkSomeCatPred _ rPullImp, MkSomeCatPred oEx1 rEx1, MkSomeCatPred oAll1 rAll1) ->
                                                            let eqReidxImp = hdReidxPreservesImp hd okN2 okN3 okF23 sub2Over3 sub1Over3 oImp isImp21 rPull2 rPull1 rPullImp
                                                             in case (hdReidxTot hd okN2 okN2 okF22 sub1Over2, hdReidxTot hd okN2 okN3 okF23 oEx1, hdReidxTot hd okN2 okN3 okF23 oAll1) of
                                                                    (MkSomeCatPred oPbP1 rPbP1, MkSomeCatPred _ rPbGEx, MkSomeCatPred _ rPbGAll) ->
                                                                        let adjEx = hdExistsAdjFwd hd okN2 okN3 okF23 sub1Over2 oEx1 rEx1 rPbGEx (hpRefl hp3 oEx1)
                                                                            adjAll = hdForallAdjFwd hd okN2 okN3 okF23 sub1Over2 oAll1 rAll1 rPbGAll (hpRefl hp3 oAll1)
                                                                         in case (hdExistsTot hd okN2 okN2 okF22 oPbP1, hdForallTot hd okN2 okN2 okF22 oPbP1) of
                                                                                (MkSomeCatPred _ ePbP2, MkSomeCatPred _ aPbP2) ->
                                                                                    case (hdBeckChevalleyExists hd okN2 okN2 okN3 okN2 okF23 okF23 okF22 okF22 sub1Over2 (MkNatPbRel (leRefl (Succ (Succ Zero)))) rPbP1 ePbP2 rEx1 rPbGEx, hdBeckChevalleyForall hd okN2 okN2 okN3 okN2 okF23 okF23 okF22 okF22 sub1Over2 (MkNatPbRel (leRefl (Succ (Succ Zero)))) rPbP1 aPbP2 rAll1 rPbGAll) of
                                                                                        (MkPreEquiv _ _, MkPreEquiv _ _) ->
                                                                                            case (dne, eqReidxImp, adjEx, adjAll, oTop, isM12, isJ12, mr12) of
                                                                                                (MkNatSHom _, MkIsImp _ _, MkNatSHom _, MkNatSHom _, _, _, _, _) -> True

-- ---------------------------------------------------------------------------
-- 8. Topos subobject tripos Sub_E and equivalence E[Sub_E] ~= E
-- ---------------------------------------------------------------------------

-- | Verify subobject classification, @Sub_E@ tripos, @E[Sub_E]@ topos/LCCC, and @E[Sub_E] ~= E@.
checkSubTriposEquiv ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {phi :: TPred prop (TriPair TriUnit TriUnit)}
        {psi :: TPred prop TriUnit}.
    AllOk (TPred prop (TriPair TriUnit TriUnit)) phi ->
    AllOk (TPred prop TriUnit) psi ->
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR ->
    Bool
checkSubTriposEquiv oPhi oPsi topos =
    let tp = ttTripos topos
        hpUU = trFiber tp @(TriPair TriUnit TriUnit) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))
     in case (hpTop hpUU, trReidxTot tp @(TriPair TriUnit prop) @prop @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(AllOk prop) @(SndRel TriUnit prop) @tr (sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop))) of
            (MkSomeTop @eq1 _ isTop1, MkSomeTriposPred @relTrue rTrue) ->
                let obj1 = ttTermObj topos isTop1
                    id1 = idTriMor tp obj1
                    id1Sub = MkTriSubObj id1 (MkTriIsMono $ \u v su sv eq -> triMorEqTrans tp (triMorEqSym (triIdLeft tp u su)) (triMorEqTrans tp eq (triIdLeft tp v sv)))
                    subRefl = triSubLeRefl tp id1Sub
                    subTrans = triSubLeTrans tp id1 subRefl subRefl
                    subTp = toposSubTripos topos rTrue
                    subTopos = toposSubTopos topos rTrue
                    subLCCC = toposSubLCCC topos rTrue
                    objF1 = subEquivFObj tp rTrue obj1
                    morFId = subEquivFMor tp rTrue id1
                    objGF1 = subEquivGObj tp rTrue objF1
                    morGFId = subEquivGMor tp rTrue morFId
                    eqFId = subEquivFId tp rTrue
                    eqGId = subEquivGId tp
                    unitIso = subEquivUnit tp rTrue obj1
                    counitIso = subEquivCounit topos rTrue objF1
                    eqFPr = subEquivFPreservesEq tp rTrue (triMorEqRefl tp)
                    eqFRf = subEquivFReflectsEq tp rTrue eqFPr
                    eqGPr = subEquivGPreservesEq tp rTrue eqFPr
                    eqGRf = subEquivGReflectsEq tp rTrue eqGPr
                 in case (triOmegaTot tp, triChiTot tp @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1, triBangTot tp @TriUnit @(AllOk TriUnit) @eq1, triCompTot tp @TriUnit @TriUnit @TriUnit @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk TriUnit) @eq1 @eq1) of
                        (MkSome5 omSp, MkSome8 @_ @_ @_ @_ @_ @_ @_ @relChi chiSp, MkSomeTriposPred @bang1 rBang1, MkSome4 spIdId) ->
                            let chiM = triSubToChi tp omSp id1Sub chiSp
                             in case triCompTot tp @TriUnit @TriUnit @prop @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk prop) @bang1 @relTrue of
                                    MkSome4 @_ @_ @_ @tb spTB ->
                                        case triEqObjTot tp @TriUnit @prop @(AllOk TriUnit) @(AllOk prop) @eq1 @relChi @tb of
                                            MkSome4 eqSp ->
                                                let recSub = triChiToSub tp isTop1 omSp rTrue chiM rBang1 spTB eqSp
                                                    eqUnitNat = subEquivUnitNat tp id1 spIdId spIdId
                                                    eqCounitNat = subEquivCounitNat topos rTrue morFId spIdId spIdId
                                                    eqFComp = subEquivFComp tp rTrue spIdId spIdId
                                                    eqGComp = subEquivGComp tp spIdId spIdId
                                                 in checkTriposFiberLaws (allOk @UnitOk) oPsi oPsi oPsi subTp
                                                        && checkTriposHyperdoctrineLaws oPhi oPsi subTp
                                                        && case (subTrans, recSub, subTopos, subLCCC, objGF1, morGFId, eqFId, eqGId, eqFComp, eqGComp, eqFRf, eqGRf, unitIso, counitIso, eqUnitNat, eqCounitNat) of
                                                            (MkSome1 (MkTriSubLe _ _), MkTriSubObj _ _, MkTriposTopos _ _ _ _ _ _ _ _, MkTriposLCCC _ _ _ _ _ _, MkTriObj _ _, MkTriMor _ _ _ _ _ _ _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkTriCatIso _ _ _ _, MkTriCatIso _ _ _ _, MkPreEquiv _ _, MkPreEquiv _ _) -> True

testToposSubTriposAndEquiv :: Bool
testToposSubTriposAndEquiv =
    checkSubTriposEquiv (allOk @(PairAlways Bool)) (allOk @SierpMid) (triposToTopos sierpinskiTripos (localicPowerCarrier boolOrderPreorder))
        && checkSubTriposEquiv (allOk @(PTopPred CombTerm (TriPair TriUnit TriUnit))) (allOk @(EqCombPred CombTerm (CComb CK))) combTermTriposTopos

-- ---------------------------------------------------------------------------
-- 9. End-to-end PCA -> Tripos -> Topos ~= RT(A) -> LCCC -> Sub_E -> E[Sub_E] ~= E
-- ---------------------------------------------------------------------------

-- | Verify the complete unification chain on Barker's Iota combinatory algebra.
testEndToEndIotaChain :: Bool
testEndToEndIotaChain =
    let topos = iotaTriposTopos
        lccc = triposToLCCC iotaTripos (realizabilityPowerCarrier (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra)
     in checkTriposToposRuntime topos
            && checkTriposLCCCRuntime lccc
            && checkRTToposEquiv (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra
            && checkSubTriposEquiv (allOk @(PTopPred IotaTerm (TriPair TriUnit TriUnit))) (allOk @(EqCombPred IotaTerm (iotaOp CK))) topos

-- ---------------------------------------------------------------------------
-- 10. Unifying Asm(A) Regular LCCC / Subobject Doctrine <-> P_A <-> Set[P_A] ~= RT(A)
-- ---------------------------------------------------------------------------

-- | Verify the complete @Asm(A) <-> P_A <-> Set[P_A] ~= RT(A) <-> Sub_E@ bridge on any PCA.
checkAsmTriposBridgeForCA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Bool
checkAsmTriposBridgeForCA k s ca =
    let regLCCC = asmRegularLCCC k s ca
        subDoc = arlSubDoctrine regLCCC
        selfAsm = assemblyToAsmSet (selfAssembly ca)
        idSelf = idAsmSetMor k s ca selfAsm
        hpSelf = arshFiber subDoc selfAsm
        eqvTri = asmSubTriposEquivPA k s ca
        subTp = teAsmTripos eqvTri
        subTopos = asmSubTriposTopos k s ca
        subLCCC = asmSubTriposLCCC k s ca
        paTp = tePATripos eqvTri
        -- Check generic Heyting preorder theorem on Sub_(Asm(A))(selfAsm)
        okSelfFiber = case hpBot hpSelf of
            MkSomeBot oBot _ -> case hpImp hpSelf (allOk @(SubTop a a)) oBot of
                MkSomeImp oNeg rNeg -> case hpImp hpSelf oNeg oBot of
                    MkSomeImp _ rNNeg ->
                        case hpDoubleNegIntro hpSelf (allOk @(SubTop a a)) oNeg (hpImpSpec hpSelf rNeg) (hpImpSpec hpSelf rNNeg) of
                            MkSubEntails _ _ -> True
        -- Check LCCC Pi_f ~= Forall_f, Frobenius, Beck-Chevalley on selfAsm
        okSubDoc =
            case ( arlLCCC regLCCC
                 , arshForallViaPi subDoc @_ @_ @_ @_ @_ @_ @_ @(SubTop a a) idSelf
                 , arshFrobenius subDoc @_ @_ @_ @_ @_ @_ @_ @(SubTop a a) @(SubTop a a) idSelf
                 , arshBCExists subDoc @_ @_ @_ @_ @_ @_ @_ @_ @_ @_ @_ @(SubTop a a) idSelf idSelf
                 , arshBCForall subDoc @_ @_ @_ @_ @_ @_ @_ @_ @_ @_ @_ @(SubTop a a) idSelf idSelf
                 ) of
                (MkAsmLCCC _ _ _ _ _ _ _ _ _ _ _ _, MkAsmSliceIso _ _ _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _) -> True
        -- Check Tripos equivalence Sub_(Asm(A)) . nabla ~= P_A across all connectives and quantifiers
        bangU = bangSetFun @TriUnit @UnitOk
        okTriEquiv =
            let entPA = paRefl @a @app @eqv @TriUnit @(EqCombPred a k) k s ca
                entP = paEntailsToPEntails entPA
                entS = tePAToSub eqvTri entP
                entP' = teSubToPA eqvTri entS
                entPA' = pEntailsToPAEntails entP'
                entC = subOkToCodiscSub (codiscSubToSubOk (paToSubEntails k s ca entPA'))
                entPA'' = subToPAEntails k s ca entC
             in case ( entPA''
                     , teTopEquiv eqvTri @TriUnit @UnitOk
                     , teBotEquiv eqvTri @TriUnit @UnitOk
                     , teMeetEquiv eqvTri @TriUnit @UnitOk @(EqCombPred a k) @(EqCombPred a s)
                     , teJoinEquiv eqvTri @TriUnit @UnitOk @(EqCombPred a k) @(EqCombPred a s)
                     , teImpEquiv eqvTri @TriUnit @UnitOk @(EqCombPred a k) @(EqCombPred a s)
                     , teReidxEquiv eqvTri @TriUnit @TriUnit @UnitOk @(BangRel TriUnit) @(EqCombPred a k)
                     , teExistsEquiv eqvTri @TriUnit @TriUnit @UnitOk @UnitOk @(BangRel TriUnit) @(EqCombPred a k) bangU
                     , teForallEquiv eqvTri @TriUnit @TriUnit @UnitOk @UnitOk @(BangRel TriUnit) @(EqCombPred a k) bangU
                     ) of
                    (_, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _) -> True
        -- Check Set[Sub_(Asm(A)) . nabla] ~= Set[P_A] ~= RT(A) and assembly embeddings
        objPA = asmSetToTriObj k s ca selfAsm
        objSub = asmSetToAsmSubTriObj k s ca selfAsm
        objBack = asmSubToPAObj k s ca objSub
        morIdPA = idTriMor paTp objPA
        morIdSub = paToAsmSubMor k s ca morIdPA
        morIdBack = asmSubToPAMor k s ca morIdSub
        spS = MkTriCompSpec MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph MkSubOkExistsGraph
        spP = MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph
        eqIdPA = asmSubToPAPreservesId @a @app @eqv @a @(AllOk a) @(RTToTriEq a a _) k s ca
        eqIdSub = paToAsmSubPreservesId @a @app @eqv @a @(AllOk a) @(RTToTriEq a a _) k s ca
        eqCompPA = asmSubToPAPreservesComp k s ca spS spP
        eqCompSub = paToAsmSubPreservesComp k s ca spP spS
        isoUnit = rtIsoToTriIso k s ca (rtEquivUnit k s ca (asmToRTObj k s ca (selfAssembly ca)))
        okCatBridge = case (objBack, morIdBack, eqIdPA, eqIdSub, eqCompPA, eqCompSub, isoUnit) of
            (MkTriObj _ _, MkTriMor _ _ _ _ _ _ _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkPreEquiv _ _, MkTriIso _ _ _ _ _ _) -> True
     in okSelfFiber
            && okSubDoc
            && okTriEquiv
            && okCatBridge
            && checkTriposFiberLaws (allOk @UnitOk) (allOk @(EqCombPred a k)) (allOk @(EqCombPred a s)) (allOk @(PTopPred a TriUnit)) subTp
            && checkTriposHyperdoctrineLaws (allOk @(PTopPred a (TriPair TriUnit TriUnit))) (allOk @(EqCombPred a k)) subTp
            && checkTriposToposRuntime subTopos
            && checkTriposLCCCRuntime subLCCC
            && checkSubTriposEquiv (allOk @(PTopPred a (TriPair TriUnit TriUnit))) (allOk @(EqCombPred a k)) subTopos

-- | Exercise the complete @Asm(A) <-> P_A <-> Set[P_A] ~= RT(A)@ bridge on @CombTerm@, @{S, K}@, and Iota.
testAsmTriposBridge :: Bool
testAsmTriposBridge =
    checkAsmTriposBridgeForCA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra
        && checkAsmTriposBridgeForCA (CComb CK) (CComb CS) skIsCombinatoryAlgebra
        && checkAsmTriposBridgeForCA (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra
        && case ( combTermAsmRegularLCCC
                , combTermAsmRegSubHyperdoctrine
                , combTermAsmCodiscSubTripos
                , combTermAsmSubTriposEquivPA
                , combTermAsmSubTriposTopos
                , combTermAsmSubTriposLCCC
                , skAsmRegularLCCC
                , skAsmRegSubHyperdoctrine
                , skAsmCodiscSubTripos
                , skAsmSubTriposEquivPA
                , skAsmSubTriposTopos
                , skAsmSubTriposLCCC
                , iotaAsmRegularLCCC
                , iotaAsmRegSubHyperdoctrine
                , iotaAsmCodiscSubTripos
                , iotaAsmSubTriposEquivPA
                , iotaAsmSubTriposTopos
                , iotaAsmSubTriposLCCC
                ) of
            ( MkAsmRegularLCCC _ _ _ _ _ _ _
                , MkAsmRegSubHyperdoctrine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                , MkTripos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                , MkTriposEquivAsmPA _ _ _ _ _ _ _ _ _ _ _ _
                , MkTriposTopos _ _ _ _ _ _ _ _
                , MkTriposLCCC _ _ _ _ _ _
                , MkAsmRegularLCCC _ _ _ _ _ _ _
                , MkAsmRegSubHyperdoctrine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                , MkTripos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                , MkTriposEquivAsmPA _ _ _ _ _ _ _ _ _ _ _ _
                , MkTriposTopos _ _ _ _ _ _ _ _
                , MkTriposLCCC _ _ _ _ _ _
                , MkAsmRegularLCCC _ _ _ _ _ _ _
                , MkAsmRegSubHyperdoctrine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                , MkTripos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                , MkTriposEquivAsmPA _ _ _ _ _ _ _ _ _ _ _ _
                , MkTriposTopos _ _ _ _ _ _ _ _
                , MkTriposLCCC _ _ _ _ _ _
                ) -> True

-- ---------------------------------------------------------------------------
-- 11. Lowering geometric morphism bridge Set[P_{SK}] -> Set[P_{CombTerm}]
-- ---------------------------------------------------------------------------

-- | Verify the lowering geometric morphism and Corollary 1.12 lifted onto @Set[P_{CombTerm}]@ and @Set[P_{SK}]@.
testSKLoweringTriposGeometric :: Bool
testSKLoweringTriposGeometric =
    case skLoweringTriposGeomBridge of
        MkExists _ bridge ->
            let objCT = asmSetToTriObj (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra (assemblyToAsmSet (selfAssembly combTermIsCombinatoryAlgebra))
                objSK = asmSetToTriObj (CComb CK) (CComb CS) skIsCombinatoryAlgebra (assemblyToAsmSet (selfAssembly skIsCombinatoryAlgebra))
                idCT = idTriMor combTermTripos objCT
                idSK = idTriMor skTripos objSK
                invObj = tgbInvObj bridge objCT
                invMor = tgbInvMor bridge idCT
                dirObj = tgbDirObj bridge objSK
                dirMor = tgbDirMor bridge idSK
                termIso = tgbPreservesTerm bridge
                dirIso = skLoweringTriposDirIso bridge objSK
             in case (invObj, invMor, dirObj, dirMor, termIso, dirIso) of
                    (MkTriObj _ _, MkTriMor _ _ _ _ _ _ _ _, MkTriObj _ _, MkTriMor _ _ _ _ _ _ _ _, MkTriIso _ _ _ _ _ _, MkTriIso _ _ _ _ _ _) -> True

-- | Exported test suite for hyperdoctrines, triposes, topoi, and LCCCs.
triposTests :: [(String, Bool)]
triposTests =
    [ ("Set localic tripos (Heyting laws, Frobenius, Beck-Chevalley, generic predicate)", testSetPropTripos)
    , ("Sierpinski tripos (intuitionistic Heyting laws + non-Boolean DNE refutation)", testSierpinskiTripos)
    , ("Bool and Nat-chain localic triposes (all tripos laws)", testBoolAndNatChainTriposes)
    , ("PCA realizability tripos P_A over CombTerm (all tripos laws + Church-boolean disjunction)", testCombTermTripos)
    , ("PCA realizability tripos P_A over {S, K} (all tripos laws + Church-boolean disjunction)", testSKTripos)
    , ("PCA realizability tripos P_A over Barker's Iota (all tripos laws + Church-boolean disjunction)", testIotaTripos)
    , ("Tripos-to-topos Set[P] (terminal, Omega, chi_m, power objects P(X) on Sierpinski & CombTerm)", testTriposTopos)
    , ("Equivalence Set[P_A] ~= RT(A) across CombTerm, {S, K}, and Barker's Iota", testRealizabilityTriposToposEquiv)
    , ("Tripos LCCC (slices, Sigma_f -| f* -| Pi_f on Sierpinski & CombTerm)", testTriposLCCC)
    , ("Regular LCCC to Hyperdoctrine (natLCCC -> natLCCCHyperdoctrine on concrete Nats)", testNatLCCCHyperdoctrine)
    , ("Topos subobject tripos Sub_E and equivalence E[Sub_E] ~= E (Sierpinski & CombTerm)", testToposSubTriposAndEquiv)
    , ("End-to-end PCA -> Tripos -> Topos ~= RT(A) -> LCCC -> Sub_E -> E[Sub_E] ~= E on Iota", testEndToEndIotaChain)
    , ("Asm(A) Regular LCCC / Subobject Doctrine <-> P_A <-> Set[P_A] ~= RT(A) across CombTerm, {S, K}, and Iota", testAsmTriposBridge)
    , ("Lowering geometric morphism Set[P_{SK}] -> Set[P_{CombTerm}] and Corollary 1.12", testSKLoweringTriposGeometric)
    ]

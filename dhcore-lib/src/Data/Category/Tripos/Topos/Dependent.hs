{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Subobject classifier @Omega@, power-set currying ('HasPowerCarrier'),
power objects @P(X)@, and the elementary topos structure on the general
tripos-to-topos category @Set[P]@ over any 'Tripos'.

Re-exports the category structure, finite limits, pullbacks, and monomorphism
theory from "Data.Category.Tripos.Topos.Limits.Dependent".

See Note [Tripos-to-topos construction Set[P]] and
Note [Power-set currying via HasPowerCarrier].
-}
module Data.Category.Tripos.Topos.Dependent (
    module Data.Category.Tripos.Topos.Limits.Dependent,

    -- * Internal-logic helpers (implication, bi-implication, sections, sub-PERs)
    Some5 (..),
    Some6 (..),
    Some8 (..),
    triImpElim,
    triImpIntro,
    triReidxImpEq,
    TriIffSpec (..),
    SomeTriIff,
    triIffTot,
    triIffRefl,
    triIffElimL,
    triIffElimR,
    triIffIntro,
    triIffSym,
    triIffTrans,
    triIffReidx,
    triGraphExists,
    TriSubObjSpec (..),
    SomeTriSubObj,
    triSubObjTot,
    triSubObj,
    triSubInclMor,
    triSubInclIsMono,

    -- * Subobject classifier Omega
    TriOmegaSpec (..),
    SomeTriOmega,
    triOmegaTot,
    triOmegaObj,
    triOmegaDiagTop,
    triTrueMor,
    TriChiSpec (..),
    SomeTriChi,
    triChiTot,
    triChiMor,
    triChiSquare,
    TriChiLiftSpec (..),
    SomeTriChiLift,
    triChiLiftTot,
    triChiPullback,
    triChiBeta,
    triChiLiftUnique,
    triChiUnique,

    -- * Power-set currying and power objects P(X)
    PairMapRel (..),
    pairMapSetFun,
    HasPowerCarrier (..),
    LocSlice (..),
    LocCurryRel (..),
    localicPowerCarrier,
    Proj3Rel (..),
    proj3SetFun,
    TriPowStrictSpec (..),
    TriPowExtSpec (..),
    TriPowEqSpec (..),
    withTriPowObj,
    triPowObj,
    triPowEvalExt,
    triMemObj,
    triMemInclMor,
    triMemInclIsMono,
    TriLamSpec (..),
    withTriLam,
    triLamMor,
    triPowBeta,
    triPowUnique,

    -- * Local elementary topos record for Set[P]
    TriposTopos (..),
    triposToTopos,
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.Topos.Limits.Dependent
import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl))

{- Note [Tripos-to-topos construction Set[P]]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Given any Set-based 'Tripos' @P@ over proposition carrier @prop@ with generic
predicate @tr :: TPred prop prop@, the category @Set[P]@ of partial equivalence
relations ('TriObj') and functional relations ('TriMor') is an elementary topos
(Hyland, Johnstone, and Pitts 1980; Pitts 2002 "Tripos Theory in Retrospect",
section 2.3; van Oosten 2008, section 2.4).

  * Category structure, terminal object @1@, binary products @X x Y@,
    equalizers @Eq(f, g)@, pullbacks @X x_Z Y@, and kernel-pair injectivity
    of monomorphisms live in "Data.Category.Tripos.Topos.Limits.Dependent".
  * The subobject classifier @Omega@ has carrier @prop@ with PER
    @eqOmega(p, q) := tr(p) <=> tr(q)@ ('TriOmegaSpec', 'triOmegaObj').
    The truth morphism @true : 1 -> Omega@ is @snd* tr@ ('triTrueMor').
    For any monomorphism @m : S -> X@ with image predicate @imgM(x) := exists s. m(s, x)@,
    the characteristic morphism @chi_m : X -> Omega@ is
    @eqX(x, x) /\ (imgM(x) <=> tr(p))@ ('triChiMor').
  * Totality of @true@ and @chi_m@ uses the generic predicate 'trGeneric' along
    the graph section @<id, chi_phi>@ ('triGraphExists').
  * Uniqueness of @chi_m@ ('triChiUnique') constructs the test subobject as the
    equalizer @Eq(phi, true . !_X)@ via 'triEqObj'.
-}

{- Note [Power-set currying via HasPowerCarrier]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In Pitts (2002, Definition 1.2), a Set-based tripos has a generic predicate
@in_X = eval_X*(tr)@ on @X x Prop^X@ such that every predicate @r@ on @X x Z@
curries to a Set-function @curry_r : Z -> Prop^X@ with
@(id_X x curry_r)*(in_X) <=> r@.

Because @TPred prop i = i %Matchable -> prop@ is matchable for first-order
predicates, currying an arbitrary relation @r :: TPred prop (TriPair x z)@ into
a matchable function @x %Matchable -> prop@ cannot use an unmatchable lambda in
abstract @prop@. Instead, 'HasPowerCarrier' packages the relational currying
map @curryR@ and its beta bi-entailment 'pcBeta'. For any concrete proposition
carrier built as a type family into @Type@ — such as @LocProp w = w %Matchable -> Type@
('localicPowerCarrier') and @RTPred a = a %Matchable -> Type@
('realizabilityPowerCarrier') — a zero-existential slice GADT ('LocSlice',
'RTSlice') makes partial application matchable and strictly positive.

This single 'HasPowerCarrier' record powers both power objects @P(X)@ in this
module and dependent products @Pi_f@ in "Data.Category.Tripos.LCCC.Dependent".
-}

-- ---------------------------------------------------------------------------
-- 1. Internal-logic helpers (implication, bi-implication, sections, sub-PERs)
-- ---------------------------------------------------------------------------

-- | Existential package of five erased type indices (plain kind @Type@).
data Some5 (p1 :: Type) (p2 :: Type) (p3 :: Type) (p4 :: Type) (p5 :: Type) (f :: p1 -> p2 -> p3 -> p4 -> p5 -> Type) where
    MkSome5 ::
        forall {p1 :: Type} {p2 :: Type} {p3 :: Type} {p4 :: Type} {p5 :: Type} {f :: p1 -> p2 -> p3 -> p4 -> p5 -> Type} (a :: p1) (b :: p2) (c :: p3) (d :: p4) (e :: p5).
        f a b c d e ->
        Some5 p1 p2 p3 p4 p5 f

-- | Existential package of six erased type indices (plain kind @Type@).
data Some6 (p1 :: Type) (p2 :: Type) (p3 :: Type) (p4 :: Type) (p5 :: Type) (p6 :: Type) (f :: p1 -> p2 -> p3 -> p4 -> p5 -> p6 -> Type) where
    MkSome6 ::
        forall {p1 :: Type} {p2 :: Type} {p3 :: Type} {p4 :: Type} {p5 :: Type} {p6 :: Type} {f :: p1 -> p2 -> p3 -> p4 -> p5 -> p6 -> Type} (a :: p1) (b :: p2) (c :: p3) (d :: p4) (e :: p5) (g :: p6).
        f a b c d e g ->
        Some6 p1 p2 p3 p4 p5 p6 f

-- | Existential package of eight erased type indices (plain kind @Type@).
data Some8 (p1 :: Type) (p2 :: Type) (p3 :: Type) (p4 :: Type) (p5 :: Type) (p6 :: Type) (p7 :: Type) (p8 :: Type) (f :: p1 -> p2 -> p3 -> p4 -> p5 -> p6 -> p7 -> p8 -> Type) where
    MkSome8 ::
        forall {p1 :: Type} {p2 :: Type} {p3 :: Type} {p4 :: Type} {p5 :: Type} {p6 :: Type} {p7 :: Type} {p8 :: Type} {f :: p1 -> p2 -> p3 -> p4 -> p5 -> p6 -> p7 -> p8 -> Type} (a :: p1) (b :: p2) (c :: p3) (d :: p4) (e :: p5) (g :: p6) (h :: p7) (k :: p8).
        f a b c d e g h k ->
        Some8 p1 p2 p3 p4 p5 p6 p7 p8 f

-- | Implication elimination (modus ponens) from an @impR@ witness.
triImpElim ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {h :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    impR i okI p q h ->
    ent i okI z h ->
    ent i okI z p ->
    ent i okI z q
triImpElim tp ir zh zp =
    let hp = trFiber tp @i @okI
     in case hpImpSpec hp ir of
            MkIsImp elim _ -> elim (allOk @z) zh zp

-- | Implication introduction from an @impR@ witness and a @meetR@ witness.
triImpIntro ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {h :: TPred prop i}
        {m :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    impR i okI p q h ->
    meetR i okI z p m ->
    ent i okI m q ->
    ent i okI z h
triImpIntro tp ir mr mq =
    let hp = trFiber tp @i @okI
     in case hpImpSpec hp ir of
            MkIsImp _ intro -> intro (allOk @z) (allOk @m) mr mq

-- | Reindexing preserves implication up to bi-entailment: @f*(p => q) <=> (f* p => f* q)@.
triReidxImpEq ::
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
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {p :: TPred prop j}
        {q :: TPred prop j}
        {h :: TPred prop j}
        {fp :: TPred prop i}
        {fq :: TPred prop i}
        {fh :: TPred prop i}
        {h2 :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    impR j okJ p q h ->
    reidxR i j okI okJ f p fp ->
    reidxR i j okI okJ f q fq ->
    reidxR i j okI okJ f h fh ->
    impR i okI fp fq h2 ->
    PreEquiv (ent i okI) fh h2
triReidxImpEq tp sf ir rp rq rh ir2 =
    let hpJ = trFiber tp @j @okJ
        hpI = trFiber tp @i @okI
     in impUnique hpI (allOk @fp) (allOk @fh) (allOk @h2) (trReidxPreservesImp tp sf (hpImpSpec hpJ ir) rp rq rh) (hpImpSpec hpI ir2)

-- | Bi-implication specification @iff := (p => q) /\ (q => p)@ with zero existentials.
type TriIffSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred prop i ->
    TPred prop i ->
    TPred prop i ->
    TPred prop i ->
    TPred prop i ->
    Type
data TriIffSpec prop meetR impR i okI p q p2q q2p iff where
    MkTriIffSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (i :: Type)
            (okI :: i -> Type)
            (p :: TPred prop i)
            (q :: TPred prop i)
            (p2q :: TPred prop i)
            (q2p :: TPred prop i)
            (iff :: TPred prop i).
        impR i okI p q p2q ->
        impR i okI q p q2p ->
        meetR i okI p2q q2p iff ->
        TriIffSpec prop meetR impR i okI p q p2q q2p iff

-- | Existential package for 'TriIffSpec'.
type SomeTriIff ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred prop i ->
    TPred prop i ->
    Type
type SomeTriIff prop meetR impR i okI p q =
    Some3 (TPred prop i) (TPred prop i) (TPred prop i) (TriIffSpec prop meetR impR i okI p q)

-- | Build a bi-implication specification for any two predicates @p@ and @q@.
triIffTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall (i :: Type) (okI :: i -> Type) (p :: TPred prop i) (q :: TPred prop i).
    SomeTriIff prop meetR impR i okI p q
triIffTot tp @i @okI @p @q =
    let hp = trFiber tp @i @okI
     in case (hpImp hp (allOk @p) (allOk @q), hpImp hp (allOk @q) (allOk @p)) of
            (MkSomeImp @p2q _ ir12, MkSomeImp @q2p _ ir21) ->
                case hpMeet hp (allOk @p2q) (allOk @q2p) of
                    MkSomeMeet _ mr _ -> MkSome3 (MkTriIffSpec ir12 ir21 mr)

-- | Forward elimination of bi-implication: from @z |- (p <=> q)@ and @z |- p@, deduce @z |- q@.
triIffElimL ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {p2q :: TPred prop i}
        {q2p :: TPred prop i}
        {iff :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p q p2q q2p iff ->
    ent i okI z iff ->
    ent i okI z p ->
    ent i okI z q
triIffElimL tp (MkTriIffSpec ir12 _ mr) zIff zp =
    let hp = trFiber tp @i @okI
     in triImpElim tp ir12 (hpTrans hp zIff (triMeetL tp mr)) zp

-- | Backward elimination of bi-implication: from @z |- (p <=> q)@ and @z |- q@, deduce @z |- p@.
triIffElimR ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {p2q :: TPred prop i}
        {q2p :: TPred prop i}
        {iff :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p q p2q q2p iff ->
    ent i okI z iff ->
    ent i okI z q ->
    ent i okI z p
triIffElimR tp (MkTriIffSpec _ ir21 mr) zIff zq =
    let hp = trFiber tp @i @okI
     in triImpElim tp ir21 (hpTrans hp zIff (triMeetR tp mr)) zq

-- | Introduction of bi-implication from both implications in context @z@.
triIffIntro ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {p2q :: TPred prop i}
        {q2p :: TPred prop i}
        {iff :: TPred prop i}
        {mzp :: TPred prop i}
        {mzq :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p q p2q q2p iff ->
    meetR i okI z p mzp ->
    ent i okI mzp q ->
    meetR i okI z q mzq ->
    ent i okI mzq p ->
    ent i okI z iff
triIffIntro tp (MkTriIffSpec ir12 ir21 mr) mzp h1 mzq h2 =
    triMeetIntro tp mr (triImpIntro tp ir12 mzp h1) (triImpIntro tp ir21 mzq h2)

-- | Reflexivity of bi-implication: @z |- (p <=> p)@ for any @z@.
triIffRefl ::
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
        {okI :: i -> Type}
        {z :: TPred prop i}
        {p :: TPred prop i}
        {p2p1 :: TPred prop i}
        {p2p2 :: TPred prop i}
        {iff :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p p p2p1 p2p2 iff ->
    ent i okI z iff
triIffRefl tp sp =
    let hp = trFiber tp @i @okI
     in case hpMeet hp (allOk @z) (allOk @p) of
            MkSomeMeet _ mzp _ ->
                triIffIntro tp sp mzp (triMeetR tp mzp) mzp (triMeetR tp mzp)

-- | Symmetry of bi-implication: @(p <=> q) |- (q <=> p)@.
triIffSym ::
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
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {p2q :: TPred prop i}
        {q2p :: TPred prop i}
        {iffPQ :: TPred prop i}
        {q2p' :: TPred prop i}
        {p2q' :: TPred prop i}
        {iffQP :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p q p2q q2p iffPQ ->
    TriIffSpec prop meetR impR i okI q p q2p' p2q' iffQP ->
    ent i okI iffPQ iffQP
triIffSym tp spPQ spQP =
    let hp = trFiber tp @i @okI
     in case (hpMeet hp (allOk @iffPQ) (allOk @q), hpMeet hp (allOk @iffPQ) (allOk @p)) of
            (MkSomeMeet _ mq _, MkSomeMeet _ mp _) ->
                triIffIntro
                    tp
                    spQP
                    mq
                    (triIffElimR tp spPQ (triMeetL tp mq) (triMeetR tp mq))
                    mp
                    (triIffElimL tp spPQ (triMeetL tp mp) (triMeetR tp mp))

-- | Transitivity of bi-implication: @(p <=> q) /\ (q <=> r) |- (p <=> r)@.
triIffTrans ::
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
        {okI :: i -> Type}
        {p :: TPred prop i}
        {q :: TPred prop i}
        {r :: TPred prop i}
        {p2q :: TPred prop i}
        {q2p :: TPred prop i}
        {iffPQ :: TPred prop i}
        {q2r :: TPred prop i}
        {r2q :: TPred prop i}
        {iffQR :: TPred prop i}
        {p2r :: TPred prop i}
        {r2p :: TPred prop i}
        {iffPR :: TPred prop i}
        {m :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p q p2q q2p iffPQ ->
    TriIffSpec prop meetR impR i okI q r q2r r2q iffQR ->
    TriIffSpec prop meetR impR i okI p r p2r r2p iffPR ->
    meetR i okI iffPQ iffQR m ->
    ent i okI m iffPR
triIffTrans tp spPQ spQR spPR mr =
    let hp = trFiber tp @i @okI
     in case (hpMeet hp (allOk @m) (allOk @p), hpMeet hp (allOk @m) (allOk @r)) of
            (MkSomeMeet _ mp _, MkSomeMeet _ mr' _) ->
                triIffIntro
                    tp
                    spPR
                    mp
                    (triIffElimL tp spQR (hpTrans hp (triMeetL tp mp) (triMeetR tp mr)) (triIffElimL tp spPQ (hpTrans hp (triMeetL tp mp) (triMeetL tp mr)) (triMeetR tp mp)))
                    mr'
                    (triIffElimR tp spPQ (hpTrans hp (triMeetL tp mr') (triMeetL tp mr)) (triIffElimR tp spQR (hpTrans hp (triMeetL tp mr') (triMeetR tp mr)) (triMeetR tp mr')))

-- | Reindexing preserves bi-implication up to bi-entailment: @f*(p <=> q) <=> (f* p <=> f* q)@.
triIffReidx ::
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
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {f :: i -> j -> Type}
        {p :: TPred prop j}
        {q :: TPred prop j}
        {p2q :: TPred prop j}
        {q2p :: TPred prop j}
        {iff :: TPred prop j}
        {fp :: TPred prop i}
        {fq :: TPred prop i}
        {fIff :: TPred prop i}
        {fp2q :: TPred prop i}
        {fq2p :: TPred prop i}
        {iffF :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ f ->
    TriIffSpec prop meetR impR j okJ p q p2q q2p iff ->
    reidxR i j okI okJ f p fp ->
    reidxR i j okI okJ f q fq ->
    reidxR i j okI okJ f iff fIff ->
    TriIffSpec prop meetR impR i okI fp fq fp2q fq2p iffF ->
    PreEquiv (ent i okI) fIff iffF
triIffReidx tp sf (MkTriIffSpec ir12 ir21 mr) rp rq rIff (MkTriIffSpec irF12 irF21 mrF) =
    let hpI = trFiber tp @i @okI
     in case (trReidxTot tp @i @j @okI @okJ @f @p2q sf, trReidxTot tp @i @j @okI @okJ @f @q2p sf) of
            (MkSomeTriposPred @r12p r12, MkSomeTriposPred @r21p r21) ->
                case hpMeet hpI (allOk @r12p) (allOk @r21p) of
                    MkSomeMeet _ mrTmp _ ->
                        let e1 = triReidxImpEq tp sf ir12 rp rq r12 irF12
                            e2 = triReidxImpEq tp sf ir21 rq rp r21 irF21
                         in preEquivTrans
                                hpI
                                (triReidxMeetEq tp sf mr r12 r21 rIff mrTmp)
                                (MkPreEquiv (triMeetCong tp mrTmp mrF (preFwd e1) (preFwd e2)) (triMeetCong tp mrF mrTmp (preBwd e1) (preBwd e2)))

{- | Section-graph existential introduction: given @s : I -> J@ and @f : J -> I@
with @f . s = id_I@, we have @s* phi |- exists_f phi@ in @P(I)@.
-}
triGraphExists ::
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
        {j :: Type}
        {okI :: i -> Type}
        {okJ :: j -> Type}
        {sec :: i -> j -> Type}
        {proj :: j -> i -> Type}
        {phi :: TPred prop j}
        {sPhi :: TPred prop i}
        {exPhi :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SetFun i j okI okJ sec ->
    SetFun j i okJ okI proj ->
    SetFunExtEq i i okI (IdRel i) (TriCompRel i j i proj sec) ->
    reidxR i j okI okJ sec phi sPhi ->
    exR j i okJ okI proj phi exPhi ->
    ent i okI sPhi exPhi
triGraphExists tp sfSec sfProj extId rSPhi ePhi =
    let hpI = trFiber tp @i @okI
        idI = idSetFun @i @okI
     in case (trReidxTot tp @j @i @okJ @okI @proj @exPhi sfProj, trReidxTot tp @i @i @okI @okI @(IdRel i) @exPhi idI) of
            (MkSomeTriposPred @pEx rPEx, MkSomeTriposPred rIdEx) ->
                case trReidxTot tp @i @j @okI @okJ @sec @pEx sfSec of
                    MkSomeTriposPred rSPEx ->
                        hpTrans
                            hpI
                            (trReidxMono tp sfSec rSPhi rSPEx (trExistsAdjFwd tp sfProj ePhi rPEx (hpRefl hpI (allOk @exPhi))))
                            (hpTrans hpI (preBwd (triReidxCompExt tp sfSec sfProj idI extId rPEx rSPEx rIdEx)) (preFwd (trReidxId tp rIdEx)))

-- | Specification of a sub-PER @eqSub(x1, x2) := eqX(x1, x2) /\ dom(x1)@ with zero existentials.
type TriSubObjSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop x ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x x) ->
    Type
data TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub where
    MkTriSubObjSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (dom :: TPred prop x)
            (dom1 :: TPred prop (TriPair x x))
            (eqSub :: TPred prop (TriPair x x)).
        reidxR (TriPair x x) x (PairOk x x okX okX) okX (FstRel x x) dom dom1 ->
        meetR (TriPair x x) (PairOk x x okX okX) eqX dom1 eqSub ->
        TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub

-- | Existential package for 'TriSubObjSpec'.
type SomeTriSubObj ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop x ->
    Type
type SomeTriSubObj prop meetR reidxR x okX eqX dom =
    Some2 (TPred prop (TriPair x x)) (TPred prop (TriPair x x)) (TriSubObjSpec prop meetR reidxR x okX eqX dom)

-- | Build a sub-PER specification for any predicate @dom@ on @(X, eqX)@.
triSubObjTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall (x :: Type) (okX :: x -> Type) (eqX :: TPred prop (TriPair x x)) (dom :: TPred prop x).
    SomeTriSubObj prop meetR reidxR x okX eqX dom
triSubObjTot tp @x @okX @eqX @dom =
    let hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
     in case trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(FstRel x x) @dom (fstSetFun @x @x @okX @okX) of
            MkSomeTriposPred @dom1 rDom1 ->
                case hpMeet hpXX (allOk @eqX) (allOk @dom1) of
                    MkSomeMeet _ mrSub _ -> MkSome2 (MkTriSubObjSpec rDom1 mrSub)

-- | Sub-PER object @(X, eqSub)@ determined by an extensional predicate @dom@ on @(X, eqX)@.
triSubObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {dom :: TPred prop x}
        {dom1 :: TPred prop (TriPair x x)}
        {eqSub :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub ->
    ( forall (dom2 :: TPred prop (TriPair x x)).
      reidxR (TriPair x x) x (PairOk x x okX okX) okX (SndRel x x) dom dom2 ->
      ent (TriPair x x) (PairOk x x okX okX) eqSub dom2
    ) ->
    TriObj prop ent meetR reidxR x okX eqSub
triSubObj tp objX (MkTriSubObjSpec rDom1 mrSub) extDom =
    let hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        hpXXX = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        sw = swapSetFun @x @x @okX @okX
        fstXX = fstSetFun @x @x @okX @okX
        sndXX = sndSetFun @x @x @okX @okX
        p12 = proj12SetFun @x @x @x @okX @okX @okX
        p23 = proj23SetFun @x @x @x @okX @okX @okX
        p13 = proj13SetFun @x @x @x @okX @okX @okX
     in MkTriObj
            { toSym = \rSwSub ->
                case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX sw, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @dom1 sw, trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(SndRel x x) @dom sndXX) of
                    (MkSomeTriposPred @swX rSwX, MkSomeTriposPred @swD rSwD, MkSomeTriposPred rDom2) ->
                        case hpMeet hpXX (allOk @swX) (allOk @swD) of
                            MkSomeMeet _ mrSw _ ->
                                let toSwX = hpTrans hpXX (triMeetL tp mrSub) (toSym objX rSwX)
                                    toSwD = hpTrans hpXX (extDom rDom2) (preFwd (triReidxCompExt tp sw fstXX sndXX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkSwapRel MkFstRel) (\_ (MkTriCompRel MkSwapRel MkFstRel) -> MkSndRel)) rDom1 rSwD rDom2))
                                 in hpTrans hpXX (triMeetIntro tp mrSw toSwX toSwD) (preBwd (triReidxMeetEq tp sw mrSub rSwX rSwD rSwSub mrSw))
            , toTrans = \r12 r23 r13 mr1223 ->
                case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @dom1 p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @dom1 p13) of
                    (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @d12 rD12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred @x13 rX13, MkSomeTriposPred @d13 rD13) ->
                        case (hpMeet hpXXX (allOk @x12) (allOk @d12), hpMeet hpXXX (allOk @x12) (allOk @x23), hpMeet hpXXX (allOk @x13) (allOk @d13)) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mrX _, MkSomeMeet _ mr13 _) ->
                                let split12 = hpTrans hpXXX (triMeetL tp mr1223) (preFwd (triReidxMeetEq tp p12 mrSub rX12 rD12 r12 mr12))
                                    toX23 = hpTrans hpXXX (triMeetR tp mr1223) (trReidxMono tp p23 r23 rX23 (triMeetL tp mrSub))
                                    toX13 = hpTrans hpXXX (triMeetIntro tp mrX (hpTrans hpXXX split12 (triMeetL tp mr12)) toX23) (toTrans objX rX12 rX23 rX13 mrX)
                                    toD13 = hpTrans hpXXX split12 (hpTrans hpXXX (triMeetR tp mr12) (preFwd (triReidxSquare tp p12 fstXX p13 fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rDom1 rD12 rDom1 rD13)))
                                 in hpTrans hpXXX (triMeetIntro tp mr13 toX13 toD13) (preBwd (triReidxMeetEq tp p13 mrSub rX13 rD13 r13 mr13))
            }

-- | Inclusion morphism @incl : Sub(X, dom) -> X@.
triSubInclMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {dom :: TPred prop x}
        {dom1 :: TPred prop (TriPair x x)}
        {eqSub :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub ->
    TriObj prop ent meetR reidxR x okX eqSub ->
    TriMor prop ent meetR reidxR exR x okX eqSub x okX eqX eqSub
triSubInclMor tp objX (MkTriSubObjSpec rDom1 mrSub) objSub =
    let idSub = idTriMor tp objSub
        hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        hpXXX = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        fstXX = fstSetFun @x @x @okX @okX
        p12 = proj12SetFun @x @x @x @okX @okX @okX
        p23 = proj23SetFun @x @x @x @okX @okX @okX
        p13 = proj13SetFun @x @x @x @okX @okX @okX
     in MkTriMor
            { tmDom = objSub
            , tmCod = objX
            , tmStrictL = tmStrictL idSub
            , tmStrictR = \rDs -> hpTrans hpXX (triMeetL tp mrSub) (toStrictR tp objX rDs)
            , tmExtL = tmExtL idSub
            , tmExtR = \rS12 rX23 rS13 mr1 ->
                case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqX p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @dom1 p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqX p13, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @dom1 p13) of
                    (MkSomeTriposPred @x12 rX12, MkSomeTriposPred @d12 rD12, MkSomeTriposPred @x13 rX13, MkSomeTriposPred @d13 rD13) ->
                        case (hpMeet hpXXX (allOk @x12) (allOk @d12), hpMeet hpXXX (allOk @x13) (allOk @d13), trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqX p23) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mr13 _, MkSomeTriposPred @x23 rX23') ->
                                case hpMeet hpXXX (allOk @x12) (allOk @x23) of
                                    MkSomeMeet _ mrX _ ->
                                        let split12 = hpTrans hpXXX (triMeetL tp mr1) (preFwd (triReidxMeetEq tp p12 mrSub rX12 rD12 rS12 mr12))
                                            toX13 = hpTrans hpXXX (triMeetIntro tp mrX (hpTrans hpXXX split12 (triMeetL tp mr12)) (hpTrans hpXXX (triMeetR tp mr1) (preFwd (triposReidxUnique tp p23 rX23 rX23')))) (toTrans objX rX12 rX23' rX13 mrX)
                                            toD13 = hpTrans hpXXX split12 (hpTrans hpXXX (triMeetR tp mr12) (preFwd (triReidxSquare tp p12 fstXX p13 fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rDom1 rD12 rDom1 rD13)))
                                         in hpTrans hpXXX (triMeetIntro tp mr13 toX13 toD13) (preBwd (triReidxMeetEq tp p13 mrSub rX13 rD13 rS13 mr13))
            , tmSingleVal = \rS12 rS13 rX23 mr1 ->
                case trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqSub p23 of
                    MkSomeTriposPred rS23 ->
                        hpTrans hpXXX (tmSingleVal idSub rS12 rS13 rS23 mr1) (trReidxMono tp p23 rS23 rX23 (triMeetL tp mrSub))
            , tmTotal = tmTotal idSub
            }

-- | Every sub-PER inclusion is a monomorphism.
triSubInclIsMono ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {dom :: TPred prop x}
        {dom1 :: TPred prop (TriPair x x)}
        {eqSub :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub ->
    TriObj prop ent meetR reidxR x okX eqSub ->
    TriIsMono prop ent meetR reidxR exR x okX eqSub x okX eqX eqSub
triSubInclIsMono tp objX sp objSub =
    let incl = triSubInclMor tp objX sp objSub
        hpXXX = trFiber tp @(TriTriple x x x) @(TripleOk x x x okX okX okX)
        p13 = proj13SetFun @x @x @x @okX @okX @okX
        p23 = proj23SetFun @x @x @x @okX @okX @okX
        p12 = proj12SetFun @x @x @x @okX @okX @okX
        p32 = proj32SetFun @x @x @x @okX @okX @okX
        sw23 = swap23SetFun @x @x @x @okX @okX @okX
        swXX = swapSetFun @x @x @okX @okX
        inj :: TriIsInj prop ent meetR reidxR x okX eqSub x okX eqSub
        inj r13 r23 r12 mr =
            case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqSub swXX, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj12Rel x x x) @eqSub p12, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @eqSub p23, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj13Rel x x x) @eqSub p13, trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj32Rel x x x) @eqSub p32) of
                (MkSomeTriposPred @swSub rSwSub, MkSomeTriposPred @a12 ra12, MkSomeTriposPred @a23 ra23, MkSomeTriposPred @a13 ra13, MkSomeTriposPred r32) ->
                    case (trReidxTot tp @(TriTriple x x x) @(TriPair x x) @(TripleOk x x x okX okX okX) @(PairOk x x okX okX) @(Proj23Rel x x x) @swSub p23, hpMeet hpXXX (allOk @a12) (allOk @a23)) of
                        (MkSomeTriposPred r23Sw, MkSomeMeet @ma1223 _ mra _) ->
                            case (trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap23Rel x x x) @a12 sw23, trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap23Rel x x x) @a23 sw23, trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap23Rel x x x) @a13 sw23, trReidxTot tp @(TriTriple x x x) @(TriTriple x x x) @(TripleOk x x x okX okX okX) @(TripleOk x x x okX okX okX) @(Swap23Rel x x x) @ma1223 sw23) of
                                (MkSomeTriposPred @sa12 rsa12, MkSomeTriposPred @sa23 rsa23, MkSomeTriposPred rsa13, MkSomeTriposPred rsaM) ->
                                    case hpMeet hpXXX (allOk @sa12) (allOk @sa23) of
                                        MkSomeMeet _ mrs _ ->
                                            let toSA12 = hpTrans hpXXX (triMeetL tp mr) (preFwd (triReidxCompExt tp sw23 p12 p13 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap23Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj12Rel) -> MkProj13Rel)) ra12 rsa12 r13))
                                                to32 = hpTrans hpXXX (triMeetR tp mr) (hpTrans hpXXX (trReidxMono tp p23 r23 r23Sw (toSym objSub rSwSub)) (preBwd (triReidxCompExt tp p23 swXX p32 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj32Rel -> MkTriCompRel MkProj23Rel MkSwapRel) (\_ (MkTriCompRel MkProj23Rel MkSwapRel) -> MkProj32Rel)) rSwSub r23Sw r32)))
                                                toSA23 = hpTrans hpXXX to32 (preFwd (triReidxCompExt tp sw23 p23 p32 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj32Rel -> MkTriCompRel MkSwap23Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj23Rel) -> MkProj32Rel)) ra23 rsa23 r32))
                                                toSAM = hpTrans hpXXX (triMeetIntro tp mrs toSA12 toSA23) (preBwd (triReidxMeetEq tp sw23 mra rsa12 rsa23 rsaM mrs))
                                                toSA13 = hpTrans hpXXX toSAM (trReidxMono tp sw23 rsaM rsa13 (toTrans objSub ra12 ra23 ra13 mra))
                                             in hpTrans hpXXX toSA13 (preBwd (triReidxCompExt tp sw23 p13 p12 (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj12Rel -> MkTriCompRel MkSwap23Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj13Rel) -> MkProj12Rel)) ra13 rsa13 r12))
     in triInjToMono tp incl inj

-- ---------------------------------------------------------------------------
-- 2. Subobject classifier Omega
-- ---------------------------------------------------------------------------

-- | Specification of the subobject classifier PER @eqOmega(p, q) := tr(p) <=> tr(q)@.
type TriOmegaSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    TPred prop prop ->
    TPred prop (TriPair prop prop) ->
    TPred prop (TriPair prop prop) ->
    TPred prop (TriPair prop prop) ->
    TPred prop (TriPair prop prop) ->
    TPred prop (TriPair prop prop) ->
    Type
data TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm where
    MkTriOmegaSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (tr :: TPred prop prop)
            (tr1 :: TPred prop (TriPair prop prop))
            (tr2 :: TPred prop (TriPair prop prop))
            (imp12 :: TPred prop (TriPair prop prop))
            (imp21 :: TPred prop (TriPair prop prop))
            (eqOm :: TPred prop (TriPair prop prop)).
        reidxR (TriPair prop prop) prop (PairOk prop prop (AllOk prop) (AllOk prop)) (AllOk prop) (FstRel prop prop) tr tr1 ->
        reidxR (TriPair prop prop) prop (PairOk prop prop (AllOk prop) (AllOk prop)) (AllOk prop) (SndRel prop prop) tr tr2 ->
        TriIffSpec prop meetR impR (TriPair prop prop) (PairOk prop prop (AllOk prop) (AllOk prop)) tr1 tr2 imp12 imp21 eqOm ->
        TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm

-- | Existential package for 'TriOmegaSpec'.
type SomeTriOmega ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    TPred prop prop ->
    Type
type SomeTriOmega prop meetR impR reidxR tr =
    Some5
        (TPred prop (TriPair prop prop))
        (TPred prop (TriPair prop prop))
        (TPred prop (TriPair prop prop))
        (TPred prop (TriPair prop prop))
        (TPred prop (TriPair prop prop))
        (TriOmegaSpec prop meetR impR reidxR tr)

-- | Build a 'TriOmegaSpec' for any 'Tripos'.
triOmegaTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    SomeTriOmega prop meetR impR reidxR tr
triOmegaTot tp =
    let fstPP = fstSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        sndPP = sndSetFun @prop @prop @(AllOk prop) @(AllOk prop)
     in case (trReidxTot tp @(TriPair prop prop) @prop @(PairOk prop prop (AllOk prop) (AllOk prop)) @(AllOk prop) @(FstRel prop prop) @tr fstPP, trReidxTot tp @(TriPair prop prop) @prop @(PairOk prop prop (AllOk prop) (AllOk prop)) @(AllOk prop) @(SndRel prop prop) @tr sndPP) of
            (MkSomeTriposPred @tr1 r1, MkSomeTriposPred @tr2 r2) ->
                case triIffTot tp @(TriPair prop prop) @(PairOk prop prop (AllOk prop) (AllOk prop)) @tr1 @tr2 of
                    MkSome3 iffSp -> MkSome5 (MkTriOmegaSpec r1 r2 iffSp)

-- | Subobject classifier object @Omega = (prop, eqOmega)@ in @Set[P]@.
triOmegaObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    TriObj prop ent meetR reidxR prop (AllOk prop) eqOm
triOmegaObj tp (MkTriOmegaSpec rTr1 rTr2 iffSp) =
    let hpPP = trFiber tp @(TriPair prop prop) @(PairOk prop prop (AllOk prop) (AllOk prop))
        hpPPP = trFiber tp @(TriTriple prop prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop))
        sw = swapSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        fstPP = fstSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        sndPP = sndSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        p12 = proj12SetFun @prop @prop @prop @(AllOk prop) @(AllOk prop) @(AllOk prop)
        p23 = proj23SetFun @prop @prop @prop @(AllOk prop) @(AllOk prop) @(AllOk prop)
        p13 = proj13SetFun @prop @prop @prop @(AllOk prop) @(AllOk prop) @(AllOk prop)
     in MkTriObj
            { toSym = \rSwOm ->
                case (trReidxTot tp @(TriPair prop prop) @(TriPair prop prop) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(SwapRel prop prop) @tr1 sw, trReidxTot tp @(TriPair prop prop) @(TriPair prop prop) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(SwapRel prop prop) @tr2 sw) of
                    (MkSomeTriposPred @sw1 rSw1, MkSomeTriposPred @sw2 rSw2) ->
                        case triIffTot tp @(TriPair prop prop) @(PairOk prop prop (AllOk prop) (AllOk prop)) @sw1 @sw2 of
                            MkSome3 iffSw ->
                                case triIffTot tp @(TriPair prop prop) @(PairOk prop prop (AllOk prop) (AllOk prop)) @tr2 @tr1 of
                                    MkSome3 iff21 ->
                                        let e1 = triReidxCompExt tp sw fstPP sndPP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkSwapRel MkFstRel) (\_ (MkTriCompRel MkSwapRel MkFstRel) -> MkSndRel)) rTr1 rSw1 rTr2
                                            e2 = triReidxCompExt tp sw sndPP fstPP (MkSetFunExtEq (\(MkPairOk _ _) MkFstRel -> MkTriCompRel MkSwapRel MkSndRel) (\_ (MkTriCompRel MkSwapRel MkSndRel) -> MkFstRel)) rTr2 rSw2 rTr1
                                            toSwIff = case (hpMeet hpPP (allOk @eqOm) (allOk @sw1), hpMeet hpPP (allOk @eqOm) (allOk @sw2)) of
                                                (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                                    triIffIntro
                                                        tp
                                                        iffSw
                                                        m1
                                                        (hpTrans hpPP (triIffElimR tp iffSp (triMeetL tp m1) (hpTrans hpPP (triMeetR tp m1) (preBwd e1))) (preFwd e2))
                                                        m2
                                                        (hpTrans hpPP (triIffElimL tp iffSp (triMeetL tp m2) (hpTrans hpPP (triMeetR tp m2) (preBwd e2))) (preFwd e1))
                                         in case iff21 of
                                                _ -> hpTrans hpPP toSwIff (preBwd (triIffReidx tp sw iffSp rSw1 rSw2 rSwOm iffSw))
            , toTrans = \r12 r23 r13 mr1223 ->
                case (trReidxTot tp @(TriTriple prop prop prop) @(TriPair prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj12Rel prop prop prop) @tr1 p12, trReidxTot tp @(TriTriple prop prop prop) @(TriPair prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj12Rel prop prop prop) @tr2 p12, trReidxTot tp @(TriTriple prop prop prop) @(TriPair prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel prop prop prop) @tr1 p23, trReidxTot tp @(TriTriple prop prop prop) @(TriPair prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel prop prop prop) @tr2 p23, trReidxTot tp @(TriTriple prop prop prop) @(TriPair prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj13Rel prop prop prop) @tr1 p13, trReidxTot tp @(TriTriple prop prop prop) @(TriPair prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj13Rel prop prop prop) @tr2 p13) of
                    (MkSomeTriposPred @t1a r1a, MkSomeTriposPred @t2a r2a, MkSomeTriposPred @t2b r2b, MkSomeTriposPred @t3b r3b, MkSomeTriposPred @t1c r1c, MkSomeTriposPred @t3c r3c) ->
                        case (triIffTot tp @(TriTriple prop prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @t1a @t2a, triIffTot tp @(TriTriple prop prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @t2b @t3b, triIffTot tp @(TriTriple prop prop prop) @(TripleOk prop prop prop (AllOk prop) (AllOk prop) (AllOk prop)) @t1c @t3c) of
                            (MkSome3 iff12, MkSome3 iff23, MkSome3 iff13) ->
                                let e1 = triReidxSquare tp p12 fstPP p13 fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rTr1 r1a rTr1 r1c
                                    e2 = triReidxSquare tp p12 sndPP p23 fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rTr2 r2a rTr1 r2b
                                    e3 = triReidxSquare tp p23 sndPP p13 sndPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rTr2 r3b rTr2 r3c
                                    toIff12 = hpTrans hpPPP (triMeetL tp mr1223) (preFwd (triIffReidx tp p12 iffSp r1a r2a r12 iff12))
                                    toIff23 = hpTrans hpPPP (triMeetR tp mr1223) (preFwd (triIffReidx tp p23 iffSp r2b r3b r23 iff23))
                                 in case (hpMeet hpPPP (allOk @_) (allOk @t1c), hpMeet hpPPP (allOk @_) (allOk @t3c)) of
                                        (MkSomeMeet _ m1 _, MkSomeMeet _ m3 _) ->
                                            let fwd =
                                                    hpTrans
                                                        hpPPP
                                                        (triIffElimL tp iff23 (hpTrans hpPPP (triMeetL tp m1) toIff23) (hpTrans hpPPP (triIffElimL tp iff12 (hpTrans hpPPP (triMeetL tp m1) toIff12) (hpTrans hpPPP (triMeetR tp m1) (preBwd e1))) (preFwd e2)))
                                                        (preFwd e3)
                                                bwd =
                                                    hpTrans
                                                        hpPPP
                                                        (triIffElimR tp iff12 (hpTrans hpPPP (triMeetL tp m3) toIff12) (hpTrans hpPPP (triIffElimR tp iff23 (hpTrans hpPPP (triMeetL tp m3) toIff23) (hpTrans hpPPP (triMeetR tp m3) (preBwd e3))) (preBwd e2)))
                                                        (preFwd e1)
                                             in hpTrans hpPPP (triIffIntro tp iff13 m1 fwd m3 bwd) (preBwd (triIffReidx tp p13 iffSp r1c r3c r13 iff13))
            }

-- | Diagonal of @Omega@ is total: for any @f : I -> prop x prop@ factoring through @diag@, @z |- f* eqOmega@.
triOmegaDiagTop ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {i :: Type}
        {okI :: i -> Type}
        {f :: i -> TriPair prop prop -> Type}
        {g :: i -> prop -> Type}
        {z :: TPred prop i}
        {fOm :: TPred prop i}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    SetFun i (TriPair prop prop) okI (PairOk prop prop (AllOk prop) (AllOk prop)) f ->
    SetFun i prop okI (AllOk prop) g ->
    SetFunExtEq i prop okI g (TriCompRel i (TriPair prop prop) prop (FstRel prop prop) f) ->
    SetFunExtEq i prop okI g (TriCompRel i (TriPair prop prop) prop (SndRel prop prop) f) ->
    reidxR i (TriPair prop prop) okI (PairOk prop prop (AllOk prop) (AllOk prop)) f eqOm fOm ->
    ent i okI z fOm
triOmegaDiagTop tp (MkTriOmegaSpec rTr1 rTr2 iffSp) sfF sfG ext1 ext2 rFOm =
    let hpI = trFiber tp @i @okI
        fstPP = fstSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        sndPP = sndSetFun @prop @prop @(AllOk prop) @(AllOk prop)
     in case (trReidxTot tp @i @(TriPair prop prop) @okI @(PairOk prop prop (AllOk prop) (AllOk prop)) @f @tr1 sfF, trReidxTot tp @i @(TriPair prop prop) @okI @(PairOk prop prop (AllOk prop) (AllOk prop)) @f @tr2 sfF, trReidxTot tp @i @prop @okI @(AllOk prop) @g @tr sfG) of
            (MkSomeTriposPred @ft1 rFT1, MkSomeTriposPred @ft2 rFT2, MkSomeTriposPred rGTr) ->
                case triIffTot tp @i @okI @ft1 @ft2 of
                    MkSome3 iffF ->
                        let e1 = triReidxCompExt tp sfF fstPP sfG ext1 rTr1 rFT1 rGTr
                            e2 = triReidxCompExt tp sfF sndPP sfG ext2 rTr2 rFT2 rGTr
                         in case (hpMeet hpI (allOk @z) (allOk @ft1), hpMeet hpI (allOk @z) (allOk @ft2)) of
                                (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                    hpTrans
                                        hpI
                                        (triIffIntro tp iffF m1 (hpTrans hpI (triMeetR tp m1) (hpTrans hpI (preBwd e1) (preFwd e2))) m2 (hpTrans hpI (triMeetR tp m2) (hpTrans hpI (preBwd e2) (preFwd e1))))
                                        (preBwd (triIffReidx tp sfF iffSp rFT1 rFT2 rFOm iffF))

-- | Truth morphism @true : 1 -> Omega@ given by @relTrue := snd* tr@.
triTrueMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {eqUnit :: TPred prop (TriPair TriUnit TriUnit)}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {relTrue :: TPred prop (TriPair TriUnit prop)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eqUnit ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR TriUnit (AllOk TriUnit) eqUnit prop (AllOk prop) eqOm relTrue
triTrueMor tp isTopUnit omSp@(MkTriOmegaSpec rTr1 rTr2 iffSp) rRelTrue =
    let obj1 = triTermObj tp isTopUnit
        objOm = triOmegaObj tp omSp
        hpUUP = trFiber tp @(TriTriple TriUnit TriUnit prop) @(TripleOk TriUnit TriUnit prop (AllOk TriUnit) (AllOk TriUnit) (AllOk prop))
        hpUPP = trFiber tp @(TriTriple TriUnit prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop))
        hpU = trFiber tp @TriUnit @(AllOk TriUnit)
        sndUP = sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        fstUP = fstSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        dsUP = diagSndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        fstPP = fstSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        sndPP = sndSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        p12UPP = proj12SetFun @TriUnit @prop @prop @(AllOk TriUnit) @(AllOk prop) @(AllOk prop)
        p23UPP = proj23SetFun @TriUnit @prop @prop @(AllOk TriUnit) @(AllOk prop) @(AllOk prop)
        p13UPP = proj13SetFun @TriUnit @prop @prop @(AllOk TriUnit) @(AllOk prop) @(AllOk prop)
     in MkTriMor
            { tmDom = obj1
            , tmCod = objOm
            , tmStrictL = \rDf -> triEntReidxTop tp (diagFstSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)) isTopUnit rDf
            , tmStrictR = \rDs ->
                triOmegaDiagTop
                    tp
                    omSp
                    dsUP
                    sndUP
                    (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel))
                    (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkSndRel) (\_ (MkTriCompRel MkDiagSndRel MkSndRel) -> MkSndRel))
                    rDs
            , tmExtL = \rEq12 rT13 rT23 mr ->
                case rEq12 of
                    _ ->
                        hpTrans
                            hpUUP
                            (triMeetR tp mr)
                            (preFwd (triReidxSquare tp (proj13SetFun @TriUnit @TriUnit @prop @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk prop)) sndUP (proj23SetFun @TriUnit @TriUnit @prop @(AllOk TriUnit) @(AllOk TriUnit) @(AllOk prop)) sndUP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rRelTrue rT13 rRelTrue rT23))
            , tmExtR = \rT12 rOm23 rT13 mr ->
                case (trReidxTot tp @(TriTriple TriUnit prop prop) @(TriPair prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel TriUnit prop prop) @tr1 p23UPP, trReidxTot tp @(TriTriple TriUnit prop prop) @(TriPair prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel TriUnit prop prop) @tr2 p23UPP) of
                    (MkSomeTriposPred @p1 rP1, MkSomeTriposPred @p2 rP2) ->
                        case triIffTot tp @(TriTriple TriUnit prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop)) @p1 @p2 of
                            MkSome3 iff23 ->
                                let e1 = triReidxSquare tp p12UPP sndUP p23UPP fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rRelTrue rT12 rTr1 rP1
                                    e2 = triReidxSquare tp p23UPP sndPP p13UPP sndUP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rTr2 rP2 rRelTrue rT13
                                 in hpTrans hpUPP (triIffElimL tp iff23 (hpTrans hpUPP (triMeetR tp mr) (preFwd (triIffReidx tp p23UPP iffSp rP1 rP2 rOm23 iff23))) (hpTrans hpUPP (triMeetL tp mr) (preFwd e1))) (preFwd e2)
            , tmSingleVal = \rT12 rT13 rOm23 mr ->
                case (trReidxTot tp @(TriTriple TriUnit prop prop) @(TriPair prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel TriUnit prop prop) @tr1 p23UPP, trReidxTot tp @(TriTriple TriUnit prop prop) @(TriPair prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel TriUnit prop prop) @tr2 p23UPP) of
                    (MkSomeTriposPred @p1 rP1, MkSomeTriposPred @p2 rP2) ->
                        case triIffTot tp @(TriTriple TriUnit prop prop) @(TripleOk TriUnit prop prop (AllOk TriUnit) (AllOk prop) (AllOk prop)) @p1 @p2 of
                            MkSome3 iff23 ->
                                let e1 = triReidxSquare tp p12UPP sndUP p23UPP fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rRelTrue rT12 rTr1 rP1
                                    e2 = triReidxSquare tp p13UPP sndUP p23UPP sndPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rRelTrue rT13 rTr2 rP2
                                 in case (hpMeet hpUPP (allOk @_) (allOk @p1), hpMeet hpUPP (allOk @_) (allOk @p2)) of
                                        (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                            hpTrans
                                                hpUPP
                                                (triIffIntro tp iff23 m1 (hpTrans hpUPP (triMeetL tp m1) (hpTrans hpUPP (triMeetR tp mr) (preFwd e2))) m2 (hpTrans hpUPP (triMeetL tp m2) (hpTrans hpUPP (triMeetL tp mr) (preFwd e1))))
                                                (preBwd (triIffReidx tp p23UPP iffSp rP1 rP2 rOm23 iff23))
            , tmTotal = \rDiag eF ->
                case rDiag of
                    _ ->
                        case hpTop hpU of
                            MkSomeTop @topU _ (MkIsTop topFn) ->
                                let chiTop = chiSetFun @prop @TriUnit @(AllOk TriUnit) @topU
                                    sec = pairSetFun (idSetFun @TriUnit @(AllOk TriUnit)) chiTop
                                    extId :: SetFunExtEq TriUnit TriUnit (AllOk TriUnit) (IdRel TriUnit) (TriCompRel TriUnit (TriPair TriUnit prop) TriUnit (FstRel TriUnit prop) (PairRel TriUnit TriUnit prop (IdRel TriUnit) (ChiRel prop TriUnit topU)))
                                    extId = MkSetFunExtEq (\MkAllOk MkIdRel -> MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkFstRel) (\_ (MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkFstRel) -> MkIdRel)
                                    extSnd :: SetFunExtEq TriUnit prop (AllOk TriUnit) (ChiRel prop TriUnit topU) (TriCompRel TriUnit (TriPair TriUnit prop) prop (SndRel TriUnit prop) (PairRel TriUnit TriUnit prop (IdRel TriUnit) (ChiRel prop TriUnit topU)))
                                    extSnd = MkSetFunExtEq (\MkAllOk MkChiRel -> MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkSndRel) (\_ (MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkSndRel) -> MkChiRel)
                                 in case (trReidxTot tp @TriUnit @prop @(AllOk TriUnit) @(AllOk prop) @(ChiRel prop TriUnit topU) @tr chiTop, trReidxTot tp @TriUnit @(TriPair TriUnit prop) @(AllOk TriUnit) @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(PairRel TriUnit TriUnit prop (IdRel TriUnit) (ChiRel prop TriUnit topU)) @relTrue sec) of
                                        (MkSomeTriposPred rChiTr, MkSomeTriposPred rSecTrue) ->
                                            let toSecTrue = hpTrans hpU (topFn (allOk @_)) (hpTrans hpU (preBwd (trGeneric tp rChiTr)) (preFwd (triReidxCompExt tp sec sndUP chiTop extSnd rRelTrue rSecTrue rChiTr)))
                                             in hpTrans hpU toSecTrue (triGraphExists tp sec fstUP extId rSecTrue eF)
            }

-- | Specification of the characteristic morphism @chi_m : X -> Omega@ with zero existentials.
type TriChiSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    forall (s :: Type) (x :: Type) ->
    (s -> Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair s x) ->
    TPred prop x ->
    TPred prop (TriPair x prop) ->
    TPred prop (TriPair x prop) ->
    TPred prop (TriPair x prop) ->
    TPred prop (TriPair x prop) ->
    TPred prop (TriPair x prop) ->
    TPred prop (TriPair x prop) ->
    TPred prop (TriPair x prop) ->
    Type
data TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 tr2 imp12 imp21 iffChi relChi where
    MkTriChiSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop)
            (s :: Type)
            (x :: Type)
            (okS :: s -> Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (relM :: TPred prop (TriPair s x))
            (imgM :: TPred prop x)
            (eqXX :: TPred prop (TriPair x prop))
            (img1 :: TPred prop (TriPair x prop))
            (tr2 :: TPred prop (TriPair x prop))
            (imp12 :: TPred prop (TriPair x prop))
            (imp21 :: TPred prop (TriPair x prop))
            (iffChi :: TPred prop (TriPair x prop))
            (relChi :: TPred prop (TriPair x prop)).
        exR (TriPair s x) x (PairOk s x okS okX) okX (SndRel s x) relM imgM ->
        reidxR (TriPair x prop) (TriPair x x) (PairOk x prop okX (AllOk prop)) (PairOk x x okX okX) (DiagFstRel x prop) eqX eqXX ->
        reidxR (TriPair x prop) x (PairOk x prop okX (AllOk prop)) okX (FstRel x prop) imgM img1 ->
        reidxR (TriPair x prop) prop (PairOk x prop okX (AllOk prop)) (AllOk prop) (SndRel x prop) tr tr2 ->
        TriIffSpec prop meetR impR (TriPair x prop) (PairOk x prop okX (AllOk prop)) img1 tr2 imp12 imp21 iffChi ->
        meetR (TriPair x prop) (PairOk x prop okX (AllOk prop)) eqXX iffChi relChi ->
        TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 tr2 imp12 imp21 iffChi relChi

-- | Existential package for 'TriChiSpec'.
type SomeTriChi ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    forall (s :: Type) (x :: Type) ->
    (s -> Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair s x) ->
    Type
type SomeTriChi prop meetR impR reidxR exR tr s x okS okX eqX relM =
    Some8
        (TPred prop x)
        (TPred prop (TriPair x prop))
        (TPred prop (TriPair x prop))
        (TPred prop (TriPair x prop))
        (TPred prop (TriPair x prop))
        (TPred prop (TriPair x prop))
        (TPred prop (TriPair x prop))
        (TPred prop (TriPair x prop))
        (TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM)

-- | Build a 'TriChiSpec' for any relation @relM : S -> X@.
triChiTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall (s :: Type) (x :: Type) (okS :: s -> Type) (okX :: x -> Type) (eqX :: TPred prop (TriPair x x)) (relM :: TPred prop (TriPair s x)).
    SomeTriChi prop meetR impR reidxR exR tr s x okS okX eqX relM
triChiTot tp @s @x @okS @okX @eqX @relM =
    let hpXP = trFiber tp @(TriPair x prop) @(PairOk x prop okX (AllOk prop))
     in case (trExistsTot tp @(TriPair s x) @x @(PairOk s x okS okX) @okX @(SndRel s x) @relM (sndSetFun @s @x @okS @okX), trReidxTot tp @(TriPair x prop) @(TriPair x x) @(PairOk x prop okX (AllOk prop)) @(PairOk x x okX okX) @(DiagFstRel x prop) @eqX (diagFstSetFun @x @prop @okX @(AllOk prop)), trReidxTot tp @(TriPair x prop) @prop @(PairOk x prop okX (AllOk prop)) @(AllOk prop) @(SndRel x prop) @tr (sndSetFun @x @prop @okX @(AllOk prop))) of
            (MkSomeTriposPred @imgM eImg, MkSomeTriposPred @eqXX rEqXX, MkSomeTriposPred @tr2 rTr2) ->
                case trReidxTot tp @(TriPair x prop) @x @(PairOk x prop okX (AllOk prop)) @okX @(FstRel x prop) @imgM (fstSetFun @x @prop @okX @(AllOk prop)) of
                    MkSomeTriposPred @img1 rImg1 ->
                        case triIffTot tp @(TriPair x prop) @(PairOk x prop okX (AllOk prop)) @img1 @tr2 of
                            MkSome3 iffSp ->
                                case hpMeet hpXP (allOk @eqXX) (allOk @_) of
                                    MkSomeMeet _ mrChi _ -> MkSome8 (MkTriChiSpec eImg rEqXX rImg1 rTr2 iffSp mrChi)

-- | Helper: extensionality of @imgM@ along @eqX@: @eqX(x1, x2) /\ imgM(x1) |- imgM(x2)@.
triImgExt ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {img1 :: TPred prop (TriPair x x)}
        {img2 :: TPred prop (TriPair x x)}
        {m :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    exR (TriPair s x) x (PairOk s x okS okX) okX (SndRel s x) relM imgM ->
    reidxR (TriPair x x) x (PairOk x x okX okX) okX (FstRel x x) imgM img1 ->
    reidxR (TriPair x x) x (PairOk x x okX okX) okX (SndRel x x) imgM img2 ->
    meetR (TriPair x x) (PairOk x x okX okX) eqX img1 m ->
    ent (TriPair x x) (PairOk x x okX okX) m img2
triImgExt tp morM eImg rImg1 rImg2 mr =
    let hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        hpSXX = trFiber tp @(TriTriple s x x) @(TripleOk s x x okS okX okX)
        fstXX = fstSetFun @x @x @okX @okX
        sndXX = sndSetFun @x @x @okX @okX
        sndSX = sndSetFun @s @x @okS @okX
        p12 = proj12SetFun @s @x @x @okS @okX @okX
        p23 = proj23SetFun @s @x @x @okS @okX @okX
        p13 = proj13SetFun @s @x @x @okS @okX @okX
        pbImg :: SetPullback (TriPair s x) (TriPair x x) x (TriTriple s x x) (PairOk s x okS okX) (PairOk x x okX okX) okX (TripleOk s x x okS okX okX) (SndRel s x) (FstRel x x) (Proj12Rel s x x) (Proj23Rel s x x)
        pbImg =
            MkSetPullback
                { spF = sndSX
                , spG = fstXX
                , spP1 = p12
                , spP2 = p23
                , spComm = \_ MkProj12Rel MkProj23Rel MkSndRel MkFstRel -> Refl
                , spFill = \(MkPairOk os ox1) (MkPairOk _ ox2) MkSndRel MkFstRel -> MkSomePbWitness (MkTripleOk os ox1 ox2) MkProj12Rel MkProj23Rel
                }
     in case (trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj12Rel s x x) @relM p12, trReidxTot tp @(TriTriple s x x) @(TriPair x x) @(TripleOk s x x okS okX okX) @(PairOk x x okX okX) @(Proj23Rel s x x) @eqX p23, trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj13Rel s x x) @relM p13, trReidxTot tp @(TriTriple s x x) @(TriPair x x) @(TripleOk s x x okS okX okX) @(PairOk x x okX okX) @(Proj23Rel s x x) @img2 p23) of
            (MkSomeTriposPred @m12 rM12, MkSomeTriposPred @x23 rX23, MkSomeTriposPred rM13, MkSomeTriposPred rP23I2) ->
                case (trExistsTot tp @(TriTriple s x x) @(TriPair x x) @(TripleOk s x x okS okX okX) @(PairOk x x okX okX) @(Proj23Rel s x x) @m12 p23, hpMeet hpSXX (allOk @x23) (allOk @m12), hpMeet hpSXX (allOk @m12) (allOk @x23)) of
                    (MkSomeTriposPred @exM12 eM12, MkSomeMeet @mXM _ mrXM _, MkSomeMeet _ mrMX _) ->
                        case (hpMeet hpXX (allOk @eqX) (allOk @exM12), trExistsTot tp @(TriTriple s x x) @(TriPair x x) @(TripleOk s x x okS okX okX) @(PairOk x x okX okX) @(Proj23Rel s x x) @mXM p23, trReidxTot tp @(TriPair s x) @x @(PairOk s x okS okX) @okX @(SndRel s x) @imgM sndSX) of
                            (MkSomeMeet _ mrXEx _, MkSomeTriposPred eMXM, MkSomeTriposPred @sImg rSImg) ->
                                case trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj13Rel s x x) @sImg p13 of
                                    MkSomeTriposPred rP13S ->
                                        let toExM12 = hpTrans hpXX (triMeetR tp mr) (preBwd (trBCExists tp pbImg rM12 eM12 eImg rImg1))
                                            toFrob = hpTrans hpXX (triMeetIntro tp mrXEx (triMeetL tp mr) toExM12) (preBwd (triposFrobenius tp p23 rX23 (hpMeetSpec hpSXX mrXM) eMXM eM12 (hpMeetSpec hpXX mrXEx)))
                                            step = hpTrans hpSXX (triMeetIntro tp mrMX (triMeetR tp mrXM) (triMeetL tp mrXM)) (hpTrans hpSXX (tmExtR morM rM12 rX23 rM13 mrMX) (hpTrans hpSXX (trReidxMono tp p13 rM13 rP13S (trExistsAdjFwd tp sndSX eImg rSImg (hpRefl (trFiber tp @x @okX) (allOk @imgM)))) (preFwd (triReidxSquare tp p13 sndSX p23 sndXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rSImg rP13S rImg2 rP23I2))))
                                         in hpTrans hpXX toFrob (trExistsAdjBwd tp p23 eMXM rP23I2 step)

-- | Helper: bi-entailment extensionality of @imgM@: @eqX(x1, x2) |- imgM(x1) <=> imgM(x2)@.
triImgIff ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {img1 :: TPred prop (TriPair x x)}
        {img2 :: TPred prop (TriPair x x)}
        {p12 :: TPred prop (TriPair x x)}
        {p21 :: TPred prop (TriPair x x)}
        {iffImg :: TPred prop (TriPair x x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    exR (TriPair s x) x (PairOk s x okS okX) okX (SndRel s x) relM imgM ->
    reidxR (TriPair x x) x (PairOk x x okX okX) okX (FstRel x x) imgM img1 ->
    reidxR (TriPair x x) x (PairOk x x okX okX) okX (SndRel x x) imgM img2 ->
    TriIffSpec prop meetR impR (TriPair x x) (PairOk x x okX okX) img1 img2 p12 p21 iffImg ->
    ent (TriPair x x) (PairOk x x okX okX) eqX iffImg
triImgIff tp morM eImg rImg1 rImg2 iffSp =
    let objX = tmCod morM
        hpXX = trFiber tp @(TriPair x x) @(PairOk x x okX okX)
        sw = swapSetFun @x @x @okX @okX
        fstXX = fstSetFun @x @x @okX @okX
        sndXX = sndSetFun @x @x @okX @okX
     in case (hpMeet hpXX (allOk @eqX) (allOk @img1), hpMeet hpXX (allOk @eqX) (allOk @img2)) of
            (MkSomeMeet @m1 _ mr1 _, MkSomeMeet _ mr2 _) ->
                case (trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @eqX sw, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @img1 sw, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @img2 sw, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(SwapRel x x) @m1 sw) of
                    (MkSomeTriposPred @swX rSwX, MkSomeTriposPred @sw1 rSw1, MkSomeTriposPred rSw2, MkSomeTriposPred rSwM1) ->
                        case hpMeet hpXX (allOk @swX) (allOk @sw1) of
                            MkSomeMeet _ mrSw _ ->
                                let fwd = triImgExt tp morM eImg rImg1 rImg2 mr1
                                    toSwX = hpTrans hpXX (triMeetL tp mr2) (toSym objX rSwX)
                                    toSw1 = hpTrans hpXX (triMeetR tp mr2) (preFwd (triReidxCompExt tp sw fstXX sndXX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkSwapRel MkFstRel) (\_ (MkTriCompRel MkSwapRel MkFstRel) -> MkSndRel)) rImg1 rSw1 rImg2))
                                    toSwM1 = hpTrans hpXX (triMeetIntro tp mrSw toSwX toSw1) (preBwd (triReidxMeetEq tp sw mr1 rSwX rSw1 rSwM1 mrSw))
                                    bwd = hpTrans hpXX toSwM1 (hpTrans hpXX (trReidxMono tp sw rSwM1 rSw2 fwd) (preBwd (triReidxCompExt tp sw sndXX fstXX (MkSetFunExtEq (\(MkPairOk _ _) MkFstRel -> MkTriCompRel MkSwapRel MkSndRel) (\_ (MkTriCompRel MkSwapRel MkSndRel) -> MkFstRel)) rImg2 rSw2 rImg1)))
                                 in triIffIntro tp iffSp mr1 fwd mr2 bwd

-- | Characteristic morphism @chi_m : X -> Omega@ of any morphism @m : S -> X@.
triChiMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    TriMor prop ent meetR reidxR exR x okX eqX prop (AllOk prop) eqOm relChi
triChiMor tp omSp@(MkTriOmegaSpec rOm1 rOm2 iffOm) morM (MkTriChiSpec eImg rEqXX rImg1 rTrC2 iffChi mrChi) =
    let objX = tmCod morM
        objOm = triOmegaObj tp omSp
        hpXP = trFiber tp @(TriPair x prop) @(PairOk x prop okX (AllOk prop))
        hpXXP = trFiber tp @(TriTriple x x prop) @(TripleOk x x prop okX okX (AllOk prop))
        hpXPP = trFiber tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop))
        hpX = trFiber tp @x @okX
        fstXP = fstSetFun @x @prop @okX @(AllOk prop)
        sndXP = sndSetFun @x @prop @okX @(AllOk prop)
        dfXP = diagFstSetFun @x @prop @okX @(AllOk prop)
        dsXP = diagSndSetFun @x @prop @okX @(AllOk prop)
        fstXX = fstSetFun @x @x @okX @okX
        sndXX = sndSetFun @x @x @okX @okX
        dsXX = diagSndSetFun @x @x @okX @okX
        fstPP = fstSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        sndPP = sndSetFun @prop @prop @(AllOk prop) @(AllOk prop)
        p12XXP = proj12SetFun @x @x @prop @okX @okX @(AllOk prop)
        p13XXP = proj13SetFun @x @x @prop @okX @okX @(AllOk prop)
        p23XXP = proj23SetFun @x @x @prop @okX @okX @(AllOk prop)
        p12XPP = proj12SetFun @x @prop @prop @okX @(AllOk prop) @(AllOk prop)
        p23XPP = proj23SetFun @x @prop @prop @okX @(AllOk prop) @(AllOk prop)
        p13XPP = proj13SetFun @x @prop @prop @okX @(AllOk prop) @(AllOk prop)
     in MkTriMor
            { tmDom = objX
            , tmCod = objOm
            , tmStrictL = \rDf -> hpTrans hpXP (triMeetL tp mrChi) (preFwd (triposReidxUnique tp dfXP rEqXX rDf))
            , tmStrictR = \rDs ->
                triOmegaDiagTop
                    tp
                    omSp
                    dsXP
                    sndXP
                    (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel))
                    (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkSndRel) (\_ (MkTriCompRel MkDiagSndRel MkSndRel) -> MkSndRel))
                    rDs
            , tmExtL = \rX12 rC13 rC23 mr ->
                case (trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x x prop) @eqXX p13XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x x prop) @iffChi p13XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel x x prop) @eqXX p23XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel x x prop) @iffChi p23XXP) of
                    (MkSomeTriposPred @e13 rE13, MkSomeTriposPred @i13 rI13, MkSomeTriposPred @e23 rE23, MkSomeTriposPred @i23 rI23) ->
                        case (hpMeet hpXXP (allOk @e13) (allOk @i13), hpMeet hpXXP (allOk @e23) (allOk @i23), trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x x prop) @img1 p13XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x x prop) @trC2 p13XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel x x prop) @img1 p23XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x prop) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel x x prop) @trC2 p23XXP) of
                            (MkSomeMeet _ mr13 _, MkSomeMeet _ mr23 _, MkSomeTriposPred @im13 rIm13, MkSomeTriposPred @tr13 rTr13, MkSomeTriposPred @im23 rIm23, MkSomeTriposPred @tr23 rTr23) ->
                                case (triIffTot tp @(TriTriple x x prop) @(TripleOk x x prop okX okX (AllOk prop)) @im13 @tr13, triIffTot tp @(TriTriple x x prop) @(TripleOk x x prop okX okX (AllOk prop)) @im23 @tr23, trReidxTot tp @(TriPair x x) @(TriPair x x) @(PairOk x x okX okX) @(PairOk x x okX okX) @(DiagSndRel x x) @eqX dsXX, trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(FstRel x x) @imgM fstXX, trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(SndRel x x) @imgM sndXX) of
                                    (MkSome3 iff13, MkSome3 iff23, MkSomeTriposPred @dsX rDsX, MkSomeTriposPred @imF rImF, MkSomeTriposPred @imS rImS) ->
                                        case (triIffTot tp @(TriPair x x) @(PairOk x x okX okX) @imF @imS, trReidxTot tp @(TriTriple x x prop) @(TriPair x x) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x x okX okX) @(Proj12Rel x x prop) @dsX p12XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x x) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x x okX okX) @(Proj12Rel x x prop) @imF p12XXP, trReidxTot tp @(TriTriple x x prop) @(TriPair x x) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x x okX okX) @(Proj12Rel x x prop) @imS p12XXP) of
                                            (MkSome3 @_ @_ @iffXX iffImXX, MkSomeTriposPred rP12Ds, MkSomeTriposPred @p12F rP12F, MkSomeTriposPred @p12S rP12S) ->
                                                case (trReidxTot tp @(TriTriple x x prop) @(TriPair x x) @(TripleOk x x prop okX okX (AllOk prop)) @(PairOk x x okX okX) @(Proj12Rel x x prop) @iffXX p12XXP, triIffTot tp @(TriTriple x x prop) @(TripleOk x x prop okX okX (AllOk prop)) @p12F @p12S) of
                                                    (MkSomeTriposPred rP12Iff, MkSome3 iffP12) ->
                                                        case (hpMeet hpXXP (allOk @_) (allOk @im23), hpMeet hpXXP (allOk @_) (allOk @tr23)) of
                                                            (MkSomeMeet _ mIm _, MkSomeMeet _ mTr _) ->
                                                                let toE23 = hpTrans hpXXP (triMeetL tp mr) (hpTrans hpXXP (trReidxMono tp p12XXP rX12 rP12Ds (toStrictR tp objX rDsX)) (preFwd (triReidxSquare tp p12XXP dsXX p23XXP dfXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagSndRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagSndRel)) rDsX rP12Ds rEqXX rE23)))
                                                                    toIff13 = hpTrans hpXXP (triMeetR tp mr) (hpTrans hpXXP (preFwd (triReidxMeetEq tp p13XXP mrChi rE13 rI13 rC13 mr13)) (hpTrans hpXXP (triMeetR tp mr13) (preFwd (triIffReidx tp p13XXP iffChi rIm13 rTr13 rI13 iff13))))
                                                                    toIff12 = hpTrans hpXXP (triMeetL tp mr) (hpTrans hpXXP (trReidxMono tp p12XXP rX12 rP12Iff (triImgIff tp morM eImg rImF rImS iffImXX)) (preFwd (triIffReidx tp p12XXP iffImXX rP12F rP12S rP12Iff iffP12)))
                                                                    e1 = triReidxSquare tp p13XXP fstXP p12XXP fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel) (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel)) rImg1 rIm13 rImF rP12F
                                                                    e2 = triReidxSquare tp p23XXP fstXP p12XXP sndXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel) (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel)) rImg1 rIm23 rImS rP12S
                                                                    eT = triReidxSquare tp p13XXP sndXP p23XXP sndXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rTrC2 rTr13 rTrC2 rTr23
                                                                    fwd = hpTrans hpXXP (triIffElimL tp iff13 (hpTrans hpXXP (triMeetL tp mIm) toIff13) (hpTrans hpXXP (triIffElimR tp iffP12 (hpTrans hpXXP (triMeetL tp mIm) toIff12) (hpTrans hpXXP (triMeetR tp mIm) (preFwd e2))) (preBwd e1))) (preFwd eT)
                                                                    bwd = hpTrans hpXXP (triIffElimL tp iffP12 (hpTrans hpXXP (triMeetL tp mTr) toIff12) (hpTrans hpXXP (triIffElimR tp iff13 (hpTrans hpXXP (triMeetL tp mTr) toIff13) (hpTrans hpXXP (triMeetR tp mTr) (preBwd eT))) (preFwd e1))) (preBwd e2)
                                                                    toI23 = hpTrans hpXXP (triIffIntro tp iff23 mIm fwd mTr bwd) (preBwd (triIffReidx tp p23XXP iffChi rIm23 rTr23 rI23 iff23))
                                                                 in hpTrans hpXXP (triMeetIntro tp mr23 toE23 toI23) (preBwd (triReidxMeetEq tp p23XXP mrChi rE23 rI23 rC23 mr23))
            , tmExtR = \rC12 rOm23 rC13 mr ->
                case (trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @eqXX p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @iffChi p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @eqXX p13XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @iffChi p13XPP) of
                    (MkSomeTriposPred @e12 rE12, MkSomeTriposPred @i12 rI12, MkSomeTriposPred @e13 rE13, MkSomeTriposPred @i13 rI13) ->
                        case (hpMeet hpXPP (allOk @e12) (allOk @i12), hpMeet hpXPP (allOk @e13) (allOk @i13), trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @img1 p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @trC2 p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel x prop prop) @tr1 p23XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel x prop prop) @tr2 p23XPP) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mr13 _, MkSomeTriposPred @im12 rIm12, MkSomeTriposPred @t12 rT12, MkSomeTriposPred @t23a rT23a, MkSomeTriposPred @t23b rT23b) ->
                                case (trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @img1 p13XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @trC2 p13XPP) of
                                    (MkSomeTriposPred @im13 rIm13, MkSomeTriposPred @t13 rT13) ->
                                        case (triIffTot tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @im12 @t12, triIffTot tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @t23a @t23b, triIffTot tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @im13 @t13) of
                                            (MkSome3 iff12, MkSome3 iff23, MkSome3 iff13) ->
                                                case (hpMeet hpXPP (allOk @_) (allOk @im13), hpMeet hpXPP (allOk @_) (allOk @t13)) of
                                                    (MkSomeMeet _ mIm _, MkSomeMeet _ mTr _) ->
                                                        let split12 = hpTrans hpXPP (triMeetL tp mr) (preFwd (triReidxMeetEq tp p12XPP mrChi rE12 rI12 rC12 mr12))
                                                            toE13 = hpTrans hpXPP split12 (hpTrans hpXPP (triMeetL tp mr12) (preFwd (triReidxSquare tp p12XPP dfXP p13XPP dfXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagFstRel)) rEqXX rE12 rEqXX rE13)))
                                                            toIff12 = hpTrans hpXPP split12 (hpTrans hpXPP (triMeetR tp mr12) (preFwd (triIffReidx tp p12XPP iffChi rIm12 rT12 rI12 iff12)))
                                                            toIff23 = hpTrans hpXPP (triMeetR tp mr) (preFwd (triIffReidx tp p23XPP iffOm rT23a rT23b rOm23 iff23))
                                                            eIm = triReidxSquare tp p12XPP fstXP p13XPP fstXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rImg1 rIm12 rImg1 rIm13
                                                            eT1 = triReidxSquare tp p12XPP sndXP p23XPP fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rTrC2 rT12 rOm1 rT23a
                                                            eT2 = triReidxSquare tp p23XPP sndPP p13XPP sndXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rOm2 rT23b rTrC2 rT13
                                                            fwd = hpTrans hpXPP (triIffElimL tp iff23 (hpTrans hpXPP (triMeetL tp mIm) toIff23) (hpTrans hpXPP (triIffElimL tp iff12 (hpTrans hpXPP (triMeetL tp mIm) toIff12) (hpTrans hpXPP (triMeetR tp mIm) (preBwd eIm))) (preFwd eT1))) (preFwd eT2)
                                                            bwd = hpTrans hpXPP (triIffElimR tp iff12 (hpTrans hpXPP (triMeetL tp mTr) toIff12) (hpTrans hpXPP (triIffElimR tp iff23 (hpTrans hpXPP (triMeetL tp mTr) toIff23) (hpTrans hpXPP (triMeetR tp mTr) (preBwd eT2))) (preBwd eT1))) (preFwd eIm)
                                                            toI13 = hpTrans hpXPP (triIffIntro tp iff13 mIm fwd mTr bwd) (preBwd (triIffReidx tp p13XPP iffChi rIm13 rT13 rI13 iff13))
                                                         in hpTrans hpXPP (triMeetIntro tp mr13 toE13 toI13) (preBwd (triReidxMeetEq tp p13XPP mrChi rE13 rI13 rC13 mr13))
            , tmSingleVal = \rC12 rC13 rOm23 mr ->
                case (trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @eqXX p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @iffChi p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @eqXX p13XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @iffChi p13XPP) of
                    (MkSomeTriposPred @e12 rE12, MkSomeTriposPred @i12 rI12, MkSomeTriposPred @e13 rE13, MkSomeTriposPred @i13 rI13) ->
                        case (hpMeet hpXPP (allOk @e12) (allOk @i12), hpMeet hpXPP (allOk @e13) (allOk @i13), trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @img1 p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj12Rel x prop prop) @trC2 p12XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @img1 p13XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair x prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj13Rel x prop prop) @trC2 p13XPP) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mr13 _, MkSomeTriposPred @im12 rIm12, MkSomeTriposPred @t12 rT12, MkSomeTriposPred @im13 rIm13, MkSomeTriposPred @t13 rT13) ->
                                case (trReidxTot tp @(TriTriple x prop prop) @(TriPair prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel x prop prop) @tr1 p23XPP, trReidxTot tp @(TriTriple x prop prop) @(TriPair prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @(PairOk prop prop (AllOk prop) (AllOk prop)) @(Proj23Rel x prop prop) @tr2 p23XPP) of
                                    (MkSomeTriposPred @t23a rT23a, MkSomeTriposPred @t23b rT23b) ->
                                        case (triIffTot tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @im12 @t12, triIffTot tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @im13 @t13, triIffTot tp @(TriTriple x prop prop) @(TripleOk x prop prop okX (AllOk prop) (AllOk prop)) @t23a @t23b) of
                                            (MkSome3 iff12, MkSome3 iff13, MkSome3 iff23) ->
                                                case (hpMeet hpXPP (allOk @_) (allOk @t23a), hpMeet hpXPP (allOk @_) (allOk @t23b)) of
                                                    (MkSomeMeet _ mA _, MkSomeMeet _ mB _) ->
                                                        let toIff12 = hpTrans hpXPP (triMeetL tp mr) (hpTrans hpXPP (preFwd (triReidxMeetEq tp p12XPP mrChi rE12 rI12 rC12 mr12)) (hpTrans hpXPP (triMeetR tp mr12) (preFwd (triIffReidx tp p12XPP iffChi rIm12 rT12 rI12 iff12))))
                                                            toIff13 = hpTrans hpXPP (triMeetR tp mr) (hpTrans hpXPP (preFwd (triReidxMeetEq tp p13XPP mrChi rE13 rI13 rC13 mr13)) (hpTrans hpXPP (triMeetR tp mr13) (preFwd (triIffReidx tp p13XPP iffChi rIm13 rT13 rI13 iff13))))
                                                            eIm = triReidxSquare tp p12XPP fstXP p13XPP fstXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rImg1 rIm12 rImg1 rIm13
                                                            eT1 = triReidxSquare tp p12XPP sndXP p23XPP fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rTrC2 rT12 rOm1 rT23a
                                                            eT2 = triReidxSquare tp p13XPP sndXP p23XPP sndPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rTrC2 rT13 rOm2 rT23b
                                                            fwd = hpTrans hpXPP (triIffElimL tp iff13 (hpTrans hpXPP (triMeetL tp mA) toIff13) (hpTrans hpXPP (triIffElimR tp iff12 (hpTrans hpXPP (triMeetL tp mA) toIff12) (hpTrans hpXPP (triMeetR tp mA) (preBwd eT1))) (preFwd eIm))) (preFwd eT2)
                                                            bwd = hpTrans hpXPP (triIffElimL tp iff12 (hpTrans hpXPP (triMeetL tp mB) toIff12) (hpTrans hpXPP (triIffElimR tp iff13 (hpTrans hpXPP (triMeetL tp mB) toIff13) (hpTrans hpXPP (triMeetR tp mB) (preBwd eT2))) (preBwd eIm))) (preFwd eT1)
                                                         in hpTrans hpXPP (triIffIntro tp iff23 mA fwd mB bwd) (preBwd (triIffReidx tp p23XPP iffOm rT23a rT23b rOm23 iff23))
            , tmTotal = \rDiag eF ->
                let chiImg = chiSetFun @prop @x @okX @imgM
                    sec = pairSetFun (idSetFun @x @okX) chiImg
                    extId :: SetFunExtEq x x okX (IdRel x) (TriCompRel x (TriPair x prop) x (FstRel x prop) (PairRel x x prop (IdRel x) (ChiRel prop x imgM)))
                    extId = MkSetFunExtEq (\_ MkIdRel -> MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkFstRel) (\_ (MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkFstRel) -> MkIdRel)
                    extDiag :: SetFunExtEq x (TriPair x x) okX (DiagRel x) (TriCompRel x (TriPair x prop) (TriPair x x) (DiagFstRel x prop) (PairRel x x prop (IdRel x) (ChiRel prop x imgM)))
                    extDiag = MkSetFunExtEq (\_ MkDiagRel -> MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkDiagFstRel) (\_ (MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkDiagFstRel) -> MkDiagRel)
                    extChi :: SetFunExtEq x prop okX (ChiRel prop x imgM) (TriCompRel x (TriPair x prop) prop (SndRel x prop) (PairRel x x prop (IdRel x) (ChiRel prop x imgM)))
                    extChi = MkSetFunExtEq (\_ MkChiRel -> MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkSndRel) (\_ (MkTriCompRel (MkPairRel MkIdRel MkChiRel) MkSndRel) -> MkChiRel)
                 in case (trReidxTot tp @x @(TriPair x prop) @okX @(PairOk x prop okX (AllOk prop)) @(PairRel x x prop (IdRel x) (ChiRel prop x imgM)) @eqXX sec, trReidxTot tp @x @(TriPair x prop) @okX @(PairOk x prop okX (AllOk prop)) @(PairRel x x prop (IdRel x) (ChiRel prop x imgM)) @iffChi sec, trReidxTot tp @x @(TriPair x prop) @okX @(PairOk x prop okX (AllOk prop)) @(PairRel x x prop (IdRel x) (ChiRel prop x imgM)) @relChi sec, trReidxTot tp @x @(TriPair x prop) @okX @(PairOk x prop okX (AllOk prop)) @(PairRel x x prop (IdRel x) (ChiRel prop x imgM)) @img1 sec, trReidxTot tp @x @(TriPair x prop) @okX @(PairOk x prop okX (AllOk prop)) @(PairRel x x prop (IdRel x) (ChiRel prop x imgM)) @trC2 sec) of
                        (MkSomeTriposPred @sEq rSEq, MkSomeTriposPred @sIff rSIff, MkSomeTriposPred rSChi, MkSomeTriposPred @sIm rSIm, MkSomeTriposPred @sTr rSTr) ->
                            case (hpMeet hpX (allOk @sEq) (allOk @sIff), triIffTot tp @x @okX @sIm @sTr, trReidxTot tp @x @x @okX @okX @(IdRel x) @imgM (idSetFun @x @okX), trReidxTot tp @x @prop @okX @(AllOk prop) @(ChiRel prop x imgM) @tr chiImg) of
                                (MkSomeMeet _ mrS _, MkSome3 iffS, MkSomeTriposPred rIdIm, MkSomeTriposPred rChiTr) ->
                                    case (hpMeet hpX (allOk @_) (allOk @sIm), hpMeet hpX (allOk @_) (allOk @sTr)) of
                                        (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                            let toSEq = preFwd (triReidxCompExt tp sec dfXP (diagSetFun @x @okX) extDiag rEqXX rSEq rDiag)
                                                eSIm = preEquivTrans hpX (preEquivSym (triReidxCompExt tp sec fstXP (idSetFun @x @okX) extId rImg1 rSIm rIdIm)) (trReidxId tp rIdIm)
                                                eSTr = preEquivTrans hpX (preEquivSym (triReidxCompExt tp sec sndXP chiImg extChi rTrC2 rSTr rChiTr)) (trGeneric tp rChiTr)
                                                toSIff = hpTrans hpX (triIffIntro tp iffS m1 (hpTrans hpX (triMeetR tp m1) (hpTrans hpX (preFwd eSIm) (preBwd eSTr))) m2 (hpTrans hpX (triMeetR tp m2) (hpTrans hpX (preFwd eSTr) (preBwd eSIm)))) (preBwd (triIffReidx tp sec iffChi rSIm rSTr rSIff iffS))
                                                toSChi = hpTrans hpX (triMeetIntro tp mrS toSEq toSIff) (preBwd (triReidxMeetEq tp sec mrChi rSEq rSIff rSChi mrS))
                                             in hpTrans hpX toSChi (triGraphExists tp sec fstXP extId rSChi eF)
            }

-- | Auxiliary section @(w, p) |-> (w, MkTriUnit, p)@ for @true . !_W@.
data UnitMidSecRel (w :: Type) (p :: Type) (a :: TriPair w p) (b :: TriTriple w TriUnit p) where
    MkUnitMidSecRel :: forall {w :: Type} {p :: Type} {vw :: w} {vp :: p}. UnitMidSecRel w p (MkTriPair vw vp) (MkTriTriple vw MkTriUnit vp)

unitMidSecSetFun ::
    forall (w :: Type) (p :: Type) (okW :: w -> Type) (okP :: p -> Type).
    SetFun (TriPair w p) (TriTriple w TriUnit p) (PairOk w p okW okP) (TripleOk w TriUnit p okW (AllOk TriUnit) okP) (UnitMidSecRel w p)
unitMidSecSetFun =
    MkSetFun
        (\(MkPairOk ow op) -> MkSomeRelOut (MkTripleOk ow MkAllOk op) MkUnitMidSecRel)
        (\_ MkUnitMidSecRel MkUnitMidSecRel -> Refl)
        (\(MkPairOk ow op) MkUnitMidSecRel -> MkTripleOk ow MkAllOk op)

-- | Auxiliary graph map @(w, x) |-> (w, x, imgM x)@ for 'triChiHToImg'.
data TripChiImgRel (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) (a :: TriPair w x) (b :: TriTriple w x prop) where
    MkTripChiImgRel ::
        forall (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) {vw :: w} {vx :: x}.
        TripChiImgRel prop w x imgM (MkTriPair vw vx) (MkTriTriple vw vx (imgM vx))

tripChiImgSetFun ::
    forall (prop :: Type) (w :: Type) (x :: Type) (okW :: w -> Type) (okX :: x -> Type) (imgM :: TPred prop x).
    SetFun (TriPair w x) (TriTriple w x prop) (PairOk w x okW okX) (TripleOk w x prop okW okX (AllOk prop)) (TripChiImgRel prop w x imgM)
tripChiImgSetFun =
    MkSetFun
        (\(MkPairOk ow ox) -> MkSomeRelOut (MkTripleOk ow ox MkAllOk) MkTripChiImgRel)
        (\_ MkTripChiImgRel MkTripChiImgRel -> Refl)
        (\(MkPairOk ow ox) MkTripChiImgRel -> MkTripleOk ow ox MkAllOk)

-- | Auxiliary projection @(w, x) |-> imgM x@.
data SndChiImgRel (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) (a :: TriPair w x) (b :: prop) where
    MkSndChiImgRel ::
        forall (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) {vw :: w} {vx :: x}.
        SndChiImgRel prop w x imgM (MkTriPair vw vx) (imgM vx)

sndChiImgSetFun ::
    forall (prop :: Type) (w :: Type) (x :: Type) (okW :: w -> Type) (okX :: x -> Type) (imgM :: TPred prop x).
    SetFun (TriPair w x) prop (PairOk w x okW okX) (AllOk prop) (SndChiImgRel prop w x imgM)
sndChiImgSetFun =
    MkSetFun
        (\(MkPairOk _ _) -> MkSomeRelOut MkAllOk MkSndChiImgRel)
        (\_ MkSndChiImgRel MkSndChiImgRel -> Refl)
        (\_ MkSndChiImgRel -> MkAllOk)

-- | Characteristic square: @chi_m . m <=> true . !_S@.
triChiSquare ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {eqUnit :: TPred prop (TriPair TriUnit TriUnit)}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}
        {bangS :: TPred prop (TriPair s TriUnit)}
        {cm12 :: TPred prop (TriTriple s x prop)}
        {cm23 :: TPred prop (TriTriple s x prop)}
        {cmm :: TPred prop (TriTriple s x prop)}
        {chiM :: TPred prop (TriPair s prop)}
        {tb12 :: TPred prop (TriTriple s TriUnit prop)}
        {tb23 :: TPred prop (TriTriple s TriUnit prop)}
        {tbm :: TPred prop (TriTriple s TriUnit prop)}
        {trueBang :: TPred prop (TriPair s prop)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eqUnit ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    reidxR (TriPair s TriUnit) (TriPair s s) (PairOk s TriUnit okS (AllOk TriUnit)) (PairOk s s okS okS) (DiagFstRel s TriUnit) eqS bangS ->
    TriCompSpec prop meetR reidxR exR s x prop okS okX (AllOk prop) relM relChi cm12 cm23 cmm chiM ->
    TriCompSpec prop meetR reidxR exR s TriUnit prop okS (AllOk TriUnit) (AllOk prop) bangS relTrue tb12 tb23 tbm trueBang ->
    TriMorEq prop ent s okS prop (AllOk prop) chiM trueBang
triChiSquare tp isTopUnit omSp rRelTrue morM chiSp@(MkTriChiSpec eImg _ rImg1 rTrC2 iffChi mrChi) rBangS spCM@(MkTriCompSpec rCM12 rCM23 mrCM eCM) spTB@(MkTriCompSpec rTB12 rTB23 mrTB eTB) =
    let morChi = triChiMor tp omSp morM chiSp
        morTrue = triTrueMor tp isTopUnit omSp rRelTrue
        morBang = triBangMor tp (tmDom morM) isTopUnit rBangS
        morCM = compTriMor tp morChi morM spCM
        morTB = compTriMor tp morTrue morBang spTB
        hpSXP = trFiber tp @(TriTriple s x prop) @(TripleOk s x prop okS okX (AllOk prop))
        hpSP = trFiber tp @(TriPair s prop) @(PairOk s prop okS (AllOk prop))
        hpX = trFiber tp @x @okX
        p12SXP = proj12SetFun @s @x @prop @okS @okX @(AllOk prop)
        p23SXP = proj23SetFun @s @x @prop @okS @okX @(AllOk prop)
        p13SXP = proj13SetFun @s @x @prop @okS @okX @(AllOk prop)
        p12SUP = proj12SetFun @s @TriUnit @prop @okS @(AllOk TriUnit) @(AllOk prop)
        p23SUP = proj23SetFun @s @TriUnit @prop @okS @(AllOk TriUnit) @(AllOk prop)
        p13SUP = proj13SetFun @s @TriUnit @prop @okS @(AllOk TriUnit) @(AllOk prop)
        secU = unitMidSecSetFun @s @prop @okS @(AllOk prop)
        sndSX = sndSetFun @s @x @okS @okX
        fstXP = fstSetFun @x @prop @okX @(AllOk prop)
        sndXP = sndSetFun @x @prop @okX @(AllOk prop)
        sndUP = sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        dfSX = diagFstSetFun @s @x @okS @okX
        dfSU = diagFstSetFun @s @TriUnit @okS @(AllOk TriUnit)
        dfSP = diagFstSetFun @s @prop @okS @(AllOk prop)
        sndSP = sndSetFun @s @prop @okS @(AllOk prop)
     in triMorEqFromLeft tp morCM morTB $
            case (trReidxTot tp @(TriPair s prop) @(TriPair s s) @(PairOk s prop okS (AllOk prop)) @(PairOk s s okS okS) @(DiagFstRel s prop) @eqS dfSP, trReidxTot tp @(TriPair s prop) @prop @(PairOk s prop okS (AllOk prop)) @(AllOk prop) @(SndRel s prop) @tr sndSP, trReidxTot tp @(TriPair s prop) @(TriTriple s TriUnit prop) @(PairOk s prop okS (AllOk prop)) @(TripleOk s TriUnit prop okS (AllOk TriUnit) (AllOk prop)) @(UnitMidSecRel s prop) @tb12 secU, trReidxTot tp @(TriPair s prop) @(TriTriple s TriUnit prop) @(PairOk s prop okS (AllOk prop)) @(TripleOk s TriUnit prop okS (AllOk TriUnit) (AllOk prop)) @(UnitMidSecRel s prop) @tb23 secU, trReidxTot tp @(TriPair s prop) @(TriTriple s TriUnit prop) @(PairOk s prop okS (AllOk prop)) @(TripleOk s TriUnit prop okS (AllOk TriUnit) (AllOk prop)) @(UnitMidSecRel s prop) @tbm secU) of
                (MkSomeTriposPred @eqSSp rEqSSp, MkSomeTriposPred @trSp rTrSp, MkSomeTriposPred @u12 rU12, MkSomeTriposPred @u23 rU23, MkSomeTriposPred rUM) ->
                    case (hpMeet hpSP (allOk @u12) (allOk @u23), hpMeet hpSP (allOk @eqSSp) (allOk @trSp)) of
                        (MkSomeMeet _ mrU _, MkSomeMeet @mSP _ mrSP _) ->
                            let unitFst :: SetFun (TriPair s prop) (TriPair s TriUnit) (PairOk s prop okS (AllOk prop)) (PairOk s TriUnit okS (AllOk TriUnit)) (UnitFstRel s prop)
                                unitFst = MkSetFun (\(MkPairOk os _) -> MkSomeRelOut (MkPairOk os MkAllOk) MkUnitFstRel) (\_ MkUnitFstRel MkUnitFstRel -> Refl) (\(MkPairOk os _) MkUnitFstRel -> MkPairOk os MkAllOk)
                                unitSnd :: SetFun (TriPair s prop) (TriPair TriUnit prop) (PairOk s prop okS (AllOk prop)) (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (UnitSndRel s prop)
                                unitSnd = MkSetFun (\(MkPairOk _ op) -> MkSomeRelOut (MkPairOk MkAllOk op) MkUnitSndRel) (\_ MkUnitSndRel MkUnitSndRel -> Refl) (\(MkPairOk _ op) MkUnitSndRel -> MkPairOk MkAllOk op)
                                toTB :: ent (TriPair s prop) (PairOk s prop okS (AllOk prop)) mSP trueBang
                                toTB =
                                    case (trReidxTot tp @(TriPair s prop) @(TriPair s TriUnit) @(PairOk s prop okS (AllOk prop)) @(PairOk s TriUnit okS (AllOk TriUnit)) @(UnitFstRel s prop) @bangS unitFst, trReidxTot tp @(TriPair s prop) @(TriPair TriUnit prop) @(PairOk s prop okS (AllOk prop)) @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(UnitSndRel s prop) @relTrue unitSnd) of
                                        (MkSomeTriposPred rUF, MkSomeTriposPred rUS) ->
                                            let toU12 =
                                                    hpTrans
                                                        hpSP
                                                        (triMeetL tp mrSP)
                                                        (hpTrans hpSP (preFwd (triReidxCompExt tp unitFst dfSU dfSP (MkSetFunExtEq (\(MkPairOk _ _) MkDiagFstRel -> MkTriCompRel MkUnitFstRel MkDiagFstRel) (\_ (MkTriCompRel MkUnitFstRel MkDiagFstRel) -> MkDiagFstRel)) rBangS rUF rEqSSp)) (preFwd (triReidxCompExt tp secU p12SUP unitFst (MkSetFunExtEq (\(MkPairOk _ _) MkUnitFstRel -> MkTriCompRel MkUnitMidSecRel MkProj12Rel) (\_ (MkTriCompRel MkUnitMidSecRel MkProj12Rel) -> MkUnitFstRel)) rTB12 rU12 rUF)))
                                                toU23 =
                                                    hpTrans
                                                        hpSP
                                                        (triMeetR tp mrSP)
                                                        (hpTrans hpSP (preFwd (triReidxCompExt tp unitSnd sndUP sndSP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkUnitSndRel MkSndRel) (\_ (MkTriCompRel MkUnitSndRel MkSndRel) -> MkSndRel)) rRelTrue rUS rTrSp)) (preFwd (triReidxCompExt tp secU p23SUP unitSnd (MkSetFunExtEq (\(MkPairOk _ _) MkUnitSndRel -> MkTriCompRel MkUnitMidSecRel MkProj23Rel) (\_ (MkTriCompRel MkUnitMidSecRel MkProj23Rel) -> MkUnitSndRel)) rTB23 rU23 rUS)))
                                             in hpTrans
                                                    hpSP
                                                    (hpTrans hpSP (triMeetIntro tp mrU toU12 toU23) (preBwd (triReidxMeetEq tp secU mrTB rU12 rU23 rUM mrU)))
                                                    (triGraphExists tp secU p13SUP (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkUnitMidSecRel MkProj13Rel) (\_ (MkTriCompRel MkUnitMidSecRel MkProj13Rel) -> MkIdRel)) rUM eTB)
                             in case (trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @trueBang p13SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @eqSSp p13SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @trSp p13SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @mSP p13SXP) of
                                    (MkSomeTriposPred rP13TB, MkSomeTriposPred @p13EqS rP13EqS, MkSomeTriposPred @p13Tr rP13Tr, MkSomeTriposPred rP13MSP) ->
                                        case (hpMeet hpSXP (allOk @p13EqS) (allOk @p13Tr), trReidxTot tp @(TriPair s x) @(TriPair s s) @(PairOk s x okS okX) @(PairOk s s okS okS) @(DiagFstRel s x) @eqS dfSX, trReidxTot tp @(TriPair s x) @x @(PairOk s x okS okX) @okX @(SndRel s x) @imgM sndSX, trReidxTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @eqXX p23SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @iffChi p23SXP) of
                                            (MkSomeMeet _ mrP13 _, MkSomeTriposPred @dfM rDfM, MkSomeTriposPred @sImg rSImg, MkSomeTriposPred @p23Eq rP23Eq, MkSomeTriposPred @p23Iff rP23Iff) ->
                                                case (trReidxTot tp @(TriTriple s x prop) @(TriPair s x) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s x okS okX) @(Proj12Rel s x prop) @dfM p12SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair s x) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s x okS okX) @(Proj12Rel s x prop) @sImg p12SXP, hpMeet hpSXP (allOk @p23Eq) (allOk @p23Iff), trReidxTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @img1 p23SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @trC2 p23SXP) of
                                                    (MkSomeTriposPred rP12Df, MkSomeTriposPred rP12SImg, MkSomeMeet _ mr23 _, MkSomeTriposPred @p23Im rP23Im, MkSomeTriposPred @p23Tr rP23Tr) ->
                                                        case triIffTot tp @(TriTriple s x prop) @(TripleOk s x prop okS okX (AllOk prop)) @p23Im @p23Tr of
                                                            MkSome3 iff23 ->
                                                                let toEqS = hpTrans hpSXP (triMeetL tp mrCM) (hpTrans hpSXP (trReidxMono tp p12SXP rCM12 rP12Df (tmStrictL morM rDfM)) (preFwd (triReidxSquare tp p12SXP dfSX p13SXP dfSP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagFstRel)) rDfM rP12Df rEqSSp rP13EqS)))
                                                                    toIm = hpTrans hpSXP (triMeetL tp mrCM) (hpTrans hpSXP (trReidxMono tp p12SXP rCM12 rP12SImg (trExistsAdjFwd tp sndSX eImg rSImg (hpRefl hpX (allOk @imgM)))) (preFwd (triReidxSquare tp p12SXP sndSX p23SXP fstXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rSImg rP12SImg rImg1 rP23Im)))
                                                                    toIff = hpTrans hpSXP (triMeetR tp mrCM) (hpTrans hpSXP (preFwd (triReidxMeetEq tp p23SXP mrChi rP23Eq rP23Iff rCM23 mr23)) (hpTrans hpSXP (triMeetR tp mr23) (preFwd (triIffReidx tp p23SXP iffChi rP23Im rP23Tr rP23Iff iff23))))
                                                                    toTr = hpTrans hpSXP (triIffElimL tp iff23 toIff toIm) (preFwd (triReidxSquare tp p23SXP sndXP p13SXP sndSP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rTrC2 rP23Tr rTrSp rP13Tr))
                                                                    toMSP = hpTrans hpSXP (triMeetIntro tp mrP13 toEqS toTr) (preBwd (triReidxMeetEq tp p13SXP mrSP rP13EqS rP13Tr rP13MSP mrP13))
                                                                 in trExistsAdjBwd tp p13SXP eCM rP13TB (hpTrans hpSXP toMSP (trReidxMono tp p13SXP rP13MSP rP13TB toTB))

-- | Auxiliary projection @(s, p) |-> (s, MkTriUnit)@.
data UnitFstRel (s :: Type) (p :: Type) (a :: TriPair s p) (b :: TriPair s TriUnit) where
    MkUnitFstRel :: forall {s :: Type} {p :: Type} {vs :: s} {vp :: p}. UnitFstRel s p (MkTriPair vs vp) (MkTriPair vs MkTriUnit)

-- | Auxiliary projection @(s, p) |-> (MkTriUnit, p)@.
data UnitSndRel (s :: Type) (p :: Type) (a :: TriPair s p) (b :: TriPair TriUnit p) where
    MkUnitSndRel :: forall {s :: Type} {p :: Type} {vs :: s} {vp :: p}. UnitSndRel s p (MkTriPair vs vp) (MkTriPair MkTriUnit vp)

-- | Helper: if @chi_m . h <=> true . k@, then @h(w, x) |- imgM(x)@.
triChiHToImg ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {s :: Type}
        {okS :: s -> Type}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relH :: TPred prop (TriPair w x)}
        {relK :: TPred prop (TriPair w TriUnit)}
        {ch12 :: TPred prop (TriTriple w x prop)}
        {ch23 :: TPred prop (TriTriple w x prop)}
        {chm :: TPred prop (TriTriple w x prop)}
        {chiH :: TPred prop (TriPair w prop)}
        {tk12 :: TPred prop (TriTriple w TriUnit prop)}
        {tk23 :: TPred prop (TriTriple w TriUnit prop)}
        {tkm :: TPred prop (TriTriple w TriUnit prop)}
        {trueK :: TPred prop (TriPair w prop)}
        {sndImg :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
    TriCompSpec prop meetR reidxR exR w x prop okW okX (AllOk prop) relH relChi ch12 ch23 chm chiH ->
    TriCompSpec prop meetR reidxR exR w TriUnit prop okW (AllOk TriUnit) (AllOk prop) relK relTrue tk12 tk23 tkm trueK ->
    TriMorEq prop ent w okW prop (AllOk prop) chiH trueK ->
    reidxR (TriPair w x) x (PairOk w x okW okX) okX (SndRel w x) imgM sndImg ->
    ent (TriPair w x) (PairOk w x okW okX) relH sndImg
triChiHToImg tp rRelTrue (MkTriChiSpec _ rEqXX rImg1 rTrC2 iffChi mrChi) morH (MkTriCompSpec rCH12 rCH23 mrCH eCH) (MkTriCompSpec _ rTK23 mrTK eTK) eqSq rSndImg =
    let hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        hpWXP = trFiber tp @(TriTriple w x prop) @(TripleOk w x prop okW okX (AllOk prop))
        hpWUP = trFiber tp @(TriTriple w TriUnit prop) @(TripleOk w TriUnit prop okW (AllOk TriUnit) (AllOk prop))
        hpWP = trFiber tp @(TriPair w prop) @(PairOk w prop okW (AllOk prop))
        p12WXP = proj12SetFun @w @x @prop @okW @okX @(AllOk prop)
        p23WXP = proj23SetFun @w @x @prop @okW @okX @(AllOk prop)
        p13WXP = proj13SetFun @w @x @prop @okW @okX @(AllOk prop)
        p23WUP = proj23SetFun @w @TriUnit @prop @okW @(AllOk TriUnit) @(AllOk prop)
        p13WUP = proj13SetFun @w @TriUnit @prop @okW @(AllOk TriUnit) @(AllOk prop)
        sndWP = sndSetFun @w @prop @okW @(AllOk prop)
        sndUP = sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        sndWX = sndSetFun @w @x @okW @okX
        dsWX = diagSndSetFun @w @x @okW @okX
        dfXP = diagFstSetFun @x @prop @okX @(AllOk prop)
        fstXP = fstSetFun @x @prop @okX @(AllOk prop)
        sndXP = sndSetFun @x @prop @okX @(AllOk prop)
        gSec = tripChiImgSetFun @prop @w @x @okW @okX @imgM
        sChi = sndChiImgSetFun @prop @w @x @okW @okX @imgM
        chiImg = chiSetFun @prop @x @okX @imgM
     in case (trReidxTot tp @(TriPair w prop) @prop @(PairOk w prop okW (AllOk prop)) @(AllOk prop) @(SndRel w prop) @tr sndWP, trReidxTot tp @(TriTriple w x prop) @(TriPair w prop) @(TripleOk w x prop okW okX (AllOk prop)) @(PairOk w prop okW (AllOk prop)) @(Proj13Rel w x prop) @chiH p13WXP, trReidxTot tp @(TriTriple w x prop) @(TriPair w prop) @(TripleOk w x prop okW okX (AllOk prop)) @(PairOk w prop okW (AllOk prop)) @(Proj13Rel w x prop) @trueK p13WXP) of
            (MkSomeTriposPred @trWP rTrWP, MkSomeTriposPred rP13CH, MkSomeTriposPred rP13TK) ->
                case (trReidxTot tp @(TriTriple w TriUnit prop) @(TriPair w prop) @(TripleOk w TriUnit prop okW (AllOk TriUnit) (AllOk prop)) @(PairOk w prop okW (AllOk prop)) @(Proj13Rel w TriUnit prop) @trWP p13WUP, trReidxTot tp @(TriTriple w x prop) @(TriPair w prop) @(TripleOk w x prop okW okX (AllOk prop)) @(PairOk w prop okW (AllOk prop)) @(Proj13Rel w x prop) @trWP p13WXP, trReidxTot tp @(TriPair w x) @(TriTriple w x prop) @(PairOk w x okW okX) @(TripleOk w x prop okW okX (AllOk prop)) @(TripChiImgRel prop w x imgM) @ch12 gSec, trReidxTot tp @(TriPair w x) @(TriTriple w x prop) @(PairOk w x okW okX) @(TripleOk w x prop okW okX (AllOk prop)) @(TripChiImgRel prop w x imgM) @ch23 gSec, trReidxTot tp @(TriPair w x) @(TriTriple w x prop) @(PairOk w x okW okX) @(TripleOk w x prop okW okX (AllOk prop)) @(TripChiImgRel prop w x imgM) @chm gSec) of
                    (MkSomeTriposPred rP13WUPTr, MkSomeTriposPred @p13Tr rP13Tr, MkSomeTriposPred @g12 rG12, MkSomeTriposPred @g23 rG23, MkSomeTriposPred rGM) ->
                        case (trReidxTot tp @(TriPair w x) @(TriTriple w x prop) @(PairOk w x okW okX) @(TripleOk w x prop okW okX (AllOk prop)) @(TripChiImgRel prop w x imgM) @p13Tr gSec, hpMeet hpWX (allOk @g12) (allOk @g23), trReidxTot tp @(TriPair w x) @(TriPair x prop) @(PairOk w x okW okX) @(PairOk x prop okX (AllOk prop)) @(SndToXP prop w x imgM) @relChi (sndToXPSetFun @prop @w @x @okW @okX @imgM), trReidxTot tp @(TriPair w x) @(TriPair x prop) @(PairOk w x okW okX) @(PairOk x prop okX (AllOk prop)) @(SndToXP prop w x imgM) @eqXX (sndToXPSetFun @prop @w @x @okW @okX @imgM), trReidxTot tp @(TriPair w x) @(TriPair x prop) @(PairOk w x okW okX) @(PairOk x prop okX (AllOk prop)) @(SndToXP prop w x imgM) @iffChi (sndToXPSetFun @prop @w @x @okW @okX @imgM)) of
                            (MkSomeTriposPred rGTr, MkSomeMeet _ mrG _, MkSomeTriposPred rSXPChi, MkSomeTriposPred @sEq rSEq, MkSomeTriposPred @sIff rSIff) ->
                                case (hpMeet hpWX (allOk @sEq) (allOk @sIff), trReidxTot tp @(TriPair w x) @(TriPair x prop) @(PairOk w x okW okX) @(PairOk x prop okX (AllOk prop)) @(SndToXP prop w x imgM) @img1 (sndToXPSetFun @prop @w @x @okW @okX @imgM), trReidxTot tp @(TriPair w x) @(TriPair x prop) @(PairOk w x okW okX) @(PairOk x prop okX (AllOk prop)) @(SndToXP prop w x imgM) @trC2 (sndToXPSetFun @prop @w @x @okW @okX @imgM), trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqX dsWX, trReidxTot tp @x @prop @okX @(AllOk prop) @(ChiRel prop x imgM) @tr chiImg, trReidxTot tp @(TriPair w x) @prop @(PairOk w x okW okX) @(AllOk prop) @(SndChiImgRel prop w x imgM) @tr sChi) of
                                    (MkSomeMeet _ mrS _, MkSomeTriposPred @sIm rSIm, MkSomeTriposPred @sT rST, MkSomeTriposPred rDsX, MkSomeTriposPred @chiTr rChiTr, MkSomeTriposPred rSChiTr) ->
                                        case (triIffTot tp @(TriPair w x) @(PairOk w x okW okX) @sIm @sT, trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @chiTr sndWX, trReidxTot tp @(TriPair w x) @(TriPair w x) @(PairOk w x okW okX) @(PairOk w x okW okX) @(IdRel (TriPair w x)) @relH (idSetFun @(TriPair w x) @(PairOk w x okW okX))) of
                                            (MkSome3 iffS, MkSomeTriposPred rSndChiTr, MkSomeTriposPred rIdH) ->
                                                case (hpMeet hpWX (allOk @relH) (allOk @sIm), hpMeet hpWX (allOk @relH) (allOk @sT)) of
                                                    (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                                        let sXP = sndToXPSetFun @prop @w @x @okW @okX @imgM
                                                            -- trueK |- trWP
                                                            tkToTr = trExistsAdjBwd tp p13WUP eTK rP13WUPTr (hpTrans hpWUP (triMeetR tp mrTK) (preFwd (triReidxSquare tp p23WUP sndUP p13WUP sndWP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rRelTrue rTK23 rTrWP rP13WUPTr)))
                                                            -- chm |- p13* trWP
                                                            chmToTr = hpTrans hpWXP (trExistsAdjFwd tp p13WXP eCH rP13CH (hpRefl hpWP (allOk @chiH))) (hpTrans hpWXP (trReidxMono tp p13WXP rP13CH rP13TK (preFwd eqSq)) (trReidxMono tp p13WXP rP13TK rP13Tr tkToTr))
                                                            -- relH |- g* ch12
                                                            toG12 = hpTrans hpWX (preBwd (trReidxId tp rIdH)) (preFwd (triReidxCompExt tp gSec p12WXP (idSetFun @(TriPair w x) @(PairOk w x okW okX)) (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkTripChiImgRel MkProj12Rel) (\_ (MkTriCompRel MkTripChiImgRel MkProj12Rel) -> MkIdRel)) rCH12 rG12 rIdH))
                                                            -- sIm <=> sndImg, sT <=> sndImg
                                                            eSIm = preEquivSym (triReidxCompExt tp sXP fstXP sndWX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkSndToXP MkFstRel) (\_ (MkTriCompRel MkSndToXP MkFstRel) -> MkSndRel)) rImg1 rSIm rSndImg)
                                                            eSChiToSnd = preEquivTrans hpWX (triReidxCompExt tp sndWX chiImg sChi (MkSetFunExtEq (\(MkPairOk _ _) MkSndChiImgRel -> MkTriCompRel MkSndRel MkChiRel) (\_ (MkTriCompRel MkSndRel MkChiRel) -> MkSndChiImgRel)) rChiTr rSndChiTr rSChiTr) (MkPreEquiv (trReidxMono tp sndWX rSndChiTr rSndImg (preFwd (trGeneric tp rChiTr))) (trReidxMono tp sndWX rSndImg rSndChiTr (preBwd (trGeneric tp rChiTr))))
                                                            eST = preEquivTrans hpWX (preEquivSym (triReidxCompExt tp sXP sndXP sChi (MkSetFunExtEq (\(MkPairOk _ _) MkSndChiImgRel -> MkTriCompRel MkSndToXP MkSndRel) (\_ (MkTriCompRel MkSndToXP MkSndRel) -> MkSndChiImgRel)) rTrC2 rST rSChiTr)) eSChiToSnd
                                                            -- relH |- sXP* relChi |- g* ch23
                                                            toSEq = hpTrans hpWX (tmStrictR morH rDsX) (preFwd (triReidxCompExt tp sXP dfXP dsWX (MkSetFunExtEq (\(MkPairOk _ _) MkDiagSndRel -> MkTriCompRel MkSndToXP MkDiagFstRel) (\_ (MkTriCompRel MkSndToXP MkDiagFstRel) -> MkDiagSndRel)) rEqXX rSEq rDsX))
                                                            toSIff = hpTrans hpWX (triIffIntro tp iffS m1 (hpTrans hpWX (triMeetR tp m1) (hpTrans hpWX (preFwd eSIm) (preBwd eST))) m2 (hpTrans hpWX (triMeetR tp m2) (hpTrans hpWX (preFwd eST) (preBwd eSIm)))) (preBwd (triIffReidx tp sXP iffChi rSIm rST rSIff iffS))
                                                            toSChi = hpTrans hpWX (triMeetIntro tp mrS toSEq toSIff) (preBwd (triReidxMeetEq tp sXP mrChi rSEq rSIff rSXPChi mrS))
                                                            toG23 = hpTrans hpWX toSChi (preFwd (triReidxCompExt tp gSec p23WXP sXP (MkSetFunExtEq (\(MkPairOk _ _) MkSndToXP -> MkTriCompRel MkTripChiImgRel MkProj23Rel) (\_ (MkTriCompRel MkTripChiImgRel MkProj23Rel) -> MkSndToXP)) rCH23 rG23 rSXPChi))
                                                            toGM = hpTrans hpWX (triMeetIntro tp mrG toG12 toG23) (preBwd (triReidxMeetEq tp gSec mrCH rG12 rG23 rGM mrG))
                                                            toGTr = hpTrans hpWX toGM (trReidxMono tp gSec rGM rGTr chmToTr)
                                                            wToWP :: SetFun (TriPair w x) (TriPair w prop) (PairOk w x okW okX) (PairOk w prop okW (AllOk prop)) (WToWPRel prop w x imgM)
                                                            wToWP = MkSetFun (\(MkPairOk ow _) -> MkSomeRelOut (MkPairOk ow MkAllOk) MkWToWPRel) (\_ MkWToWPRel MkWToWPRel -> Refl) (\(MkPairOk ow _) MkWToWPRel -> MkPairOk ow MkAllOk)
                                                         in case trReidxTot tp @(TriPair w x) @(TriPair w prop) @(PairOk w x okW okX) @(PairOk w prop okW (AllOk prop)) @(WToWPRel prop w x imgM) @trWP wToWP of
                                                                MkSomeTriposPred rWTr ->
                                                                    hpTrans
                                                                        hpWX
                                                                        toGTr
                                                                        (hpTrans hpWX (preBwd (triReidxCompExt tp gSec p13WXP wToWP (MkSetFunExtEq (\(MkPairOk _ _) MkWToWPRel -> MkTriCompRel MkTripChiImgRel MkProj13Rel) (\_ (MkTriCompRel MkTripChiImgRel MkProj13Rel) -> MkWToWPRel)) rP13Tr rGTr rWTr)) (hpTrans hpWX (preBwd (triReidxCompExt tp wToWP sndWP sChi (MkSetFunExtEq (\(MkPairOk _ _) MkSndChiImgRel -> MkTriCompRel MkWToWPRel MkSndRel) (\_ (MkTriCompRel MkWToWPRel MkSndRel) -> MkSndChiImgRel)) rTrWP rWTr rSChiTr)) (preFwd eSChiToSnd)))

-- | Auxiliary map @(w, x) |-> (w, imgM x)@.
data WToWPRel (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) (a :: TriPair w x) (b :: TriPair w prop) where
    MkWToWPRel ::
        forall (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) {vw :: w} {vx :: x}.
        WToWPRel prop w x imgM (MkTriPair vw vx) (MkTriPair vw (imgM vx))

-- | Auxiliary map @(w, x) |-> (x, imgM x)@.
data SndToXP (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) (a :: TriPair w x) (b :: TriPair x prop) where
    MkSndToXP ::
        forall (prop :: Type) (w :: Type) (x :: Type) (imgM :: TPred prop x) {vw :: w} {vx :: x}.
        SndToXP prop w x imgM (MkTriPair vw vx) (MkTriPair vx (imgM vx))

sndToXPSetFun ::
    forall (prop :: Type) (w :: Type) (x :: Type) (okW :: w -> Type) (okX :: x -> Type) (imgM :: TPred prop x).
    SetFun (TriPair w x) (TriPair x prop) (PairOk w x okW okX) (PairOk x prop okX (AllOk prop)) (SndToXP prop w x imgM)
sndToXPSetFun =
    MkSetFun
        (\(MkPairOk _ ox) -> MkSomeRelOut (MkPairOk ox MkAllOk) MkSndToXP)
        (\_ MkSndToXP MkSndToXP -> Refl)
        (\(MkPairOk _ ox) MkSndToXP -> MkPairOk ox MkAllOk)

-- | Specification of the pullback mediator @u : W -> S@ for @chi_m@, with zero existentials.
type TriChiLiftSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (w :: Type) (s :: Type) (x :: Type) ->
    (w -> Type) ->
    (s -> Type) ->
    (x -> Type) ->
    TPred prop (TriPair w x) ->
    TPred prop (TriPair s x) ->
    TPred prop (TriTriple w s x) ->
    TPred prop (TriTriple w s x) ->
    TPred prop (TriTriple w s x) ->
    TPred prop (TriPair w s) ->
    Type
data TriChiLiftSpec prop meetR reidxR exR w s x okW okS okX relH relM h13 m23 hm relU where
    MkTriChiLiftSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (w :: Type)
            (s :: Type)
            (x :: Type)
            (okW :: w -> Type)
            (okS :: s -> Type)
            (okX :: x -> Type)
            (relH :: TPred prop (TriPair w x))
            (relM :: TPred prop (TriPair s x))
            (h13 :: TPred prop (TriTriple w s x))
            (m23 :: TPred prop (TriTriple w s x))
            (hm :: TPred prop (TriTriple w s x))
            (relU :: TPred prop (TriPair w s)).
        reidxR (TriTriple w s x) (TriPair w x) (TripleOk w s x okW okS okX) (PairOk w x okW okX) (Proj13Rel w s x) relH h13 ->
        reidxR (TriTriple w s x) (TriPair s x) (TripleOk w s x okW okS okX) (PairOk s x okS okX) (Proj23Rel w s x) relM m23 ->
        meetR (TriTriple w s x) (TripleOk w s x okW okS okX) h13 m23 hm ->
        exR (TriTriple w s x) (TriPair w s) (TripleOk w s x okW okS okX) (PairOk w s okW okS) (Proj12Rel w s x) hm relU ->
        TriChiLiftSpec prop meetR reidxR exR w s x okW okS okX relH relM h13 m23 hm relU

-- | Existential package for 'TriChiLiftSpec'.
type SomeTriChiLift ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (w :: Type) (s :: Type) (x :: Type) ->
    (w -> Type) ->
    (s -> Type) ->
    (x -> Type) ->
    TPred prop (TriPair w x) ->
    TPred prop (TriPair s x) ->
    Type
type SomeTriChiLift prop meetR reidxR exR w s x okW okS okX relH relM =
    Some4
        (TPred prop (TriTriple w s x))
        (TPred prop (TriTriple w s x))
        (TPred prop (TriTriple w s x))
        (TPred prop (TriPair w s))
        (TriChiLiftSpec prop meetR reidxR exR w s x okW okS okX relH relM)

-- | Build a 'TriChiLiftSpec' for any @relH : W -> X@ and @relM : S -> X@.
triChiLiftTot ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    forall (w :: Type) (s :: Type) (x :: Type) (okW :: w -> Type) (okS :: s -> Type) (okX :: x -> Type) (relH :: TPred prop (TriPair w x)) (relM :: TPred prop (TriPair s x)).
    SomeTriChiLift prop meetR reidxR exR w s x okW okS okX relH relM
triChiLiftTot tp @w @s @x @okW @okS @okX @relH @relM =
    let hpWSX = trFiber tp @(TriTriple w s x) @(TripleOk w s x okW okS okX)
     in case (trReidxTot tp @(TriTriple w s x) @(TriPair w x) @(TripleOk w s x okW okS okX) @(PairOk w x okW okX) @(Proj13Rel w s x) @relH (proj13SetFun @w @s @x @okW @okS @okX), trReidxTot tp @(TriTriple w s x) @(TriPair s x) @(TripleOk w s x okW okS okX) @(PairOk s x okS okX) @(Proj23Rel w s x) @relM (proj23SetFun @w @s @x @okW @okS @okX)) of
            (MkSomeTriposPred @h13 rH13, MkSomeTriposPred @m23 rM23) ->
                case hpMeet hpWSX (allOk @h13) (allOk @m23) of
                    MkSomeMeet @hm _ mrHM _ ->
                        case trExistsTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @hm (proj12SetFun @w @s @x @okW @okS @okX) of
                            MkSomeTriposPred eU -> MkSome4 (MkTriChiLiftSpec rH13 rM23 mrHM eU)

-- | Auxiliary projection @((w, s1, s2, x1), x2) |-> (w, s2, x2)@ for 'triChiPullback'.
data QxWS2X2Rel (w :: Type) (s :: Type) (x :: Type) (a :: TriPair (TriQuad w s s x) x) (b :: TriTriple w s x) where
    MkQxWS2X2Rel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {x1 :: x} {x2 :: x}. QxWS2X2Rel w s x (MkTriPair (MkTriQuad vw s1 s2 x1) x2) (MkTriTriple vw s2 x2)

-- | Auxiliary projection @((w, s1, s2, x1), x2) |-> (w, x1, x2)@.
data QxWX1X2Rel (w :: Type) (s :: Type) (x :: Type) (a :: TriPair (TriQuad w s s x) x) (b :: TriTriple w x x) where
    MkQxWX1X2Rel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {x1 :: x} {x2 :: x}. QxWX1X2Rel w s x (MkTriPair (MkTriQuad vw s1 s2 x1) x2) (MkTriTriple vw x1 x2)

-- | Auxiliary projection @((w, s1, s2, x1), x2) |-> (s1, x1, x2)@.
data QxS1X1X2Rel (w :: Type) (s :: Type) (x :: Type) (a :: TriPair (TriQuad w s s x) x) (b :: TriTriple s x x) where
    MkQxS1X1X2Rel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {x1 :: x} {x2 :: x}. QxS1X1X2Rel w s x (MkTriPair (MkTriQuad vw s1 s2 x1) x2) (MkTriTriple s1 x1 x2)

-- | Auxiliary projection @((w, s1, s2, x1), x2) |-> (s1, s2, x2)@.
data QxS1S2X2Rel (w :: Type) (s :: Type) (x :: Type) (a :: TriPair (TriQuad w s s x) x) (b :: TriTriple s s x) where
    MkQxS1S2X2Rel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {x1 :: x} {x2 :: x}. QxS1S2X2Rel w s x (MkTriPair (MkTriQuad vw s1 s2 x1) x2) (MkTriTriple s1 s2 x2)

-- | Auxiliary projection @(w, s, x) |-> w@.
data P1WSXRel (w :: Type) (s :: Type) (x :: Type) (a :: TriTriple w s x) (b :: w) where
    MkP1WSXRel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {vs :: s} {vx :: x}. P1WSXRel w s x (MkTriTriple vw vs vx) vw

-- | Pullback mediator @u : W -> S@ for the characteristic square of a monomorphism @m : S -> X@.
triChiPullback ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relH :: TPred prop (TriPair w x)}
        {relK :: TPred prop (TriPair w TriUnit)}
        {ch12 :: TPred prop (TriTriple w x prop)}
        {ch23 :: TPred prop (TriTriple w x prop)}
        {chm :: TPred prop (TriTriple w x prop)}
        {chiH :: TPred prop (TriPair w prop)}
        {tk12 :: TPred prop (TriTriple w TriUnit prop)}
        {tk23 :: TPred prop (TriTriple w TriUnit prop)}
        {tkm :: TPred prop (TriTriple w TriUnit prop)}
        {trueK :: TPred prop (TriPair w prop)}
        {h13 :: TPred prop (TriTriple w s x)}
        {m23 :: TPred prop (TriTriple w s x)}
        {hm :: TPred prop (TriTriple w s x)}
        {relU :: TPred prop (TriPair w s)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
    TriCompSpec prop meetR reidxR exR w x prop okW okX (AllOk prop) relH relChi ch12 ch23 chm chiH ->
    TriCompSpec prop meetR reidxR exR w TriUnit prop okW (AllOk TriUnit) (AllOk prop) relK relTrue tk12 tk23 tkm trueK ->
    TriMorEq prop ent w okW prop (AllOk prop) chiH trueK ->
    TriChiLiftSpec prop meetR reidxR exR w s x okW okS okX relH relM h13 m23 hm relU ->
    TriMor prop ent meetR reidxR exR w okW eqW s okS eqS relU
triChiPullback tp rRelTrue morM isMono chiSp@(MkTriChiSpec eImg _ _ _ _ _) morH spCH spTK eqSq (MkTriChiLiftSpec rH13 rM23 mrHM eU) =
    let objW = tmDom morH
        objS = tmDom morM
        injM :: TriIsInj prop ent meetR reidxR s okS eqS x okX relM
        injM = triMonoToInj tp morM isMono
        hpW = trFiber tp @w @okW
        hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        hpWSX = trFiber tp @(TriTriple w s x) @(TripleOk w s x okW okS okX)
        hpWWS = trFiber tp @(TriTriple w w s) @(TripleOk w w s okW okW okS)
        hpWSS = trFiber tp @(TriTriple w s s) @(TripleOk w s s okW okS okS)
        hpQwwsx = trFiber tp @(TriQuad w w s x) @(QuadOk w w s x okW okW okS okX)
        hpQwssx = trFiber tp @(TriQuad w s s x) @(QuadOk w s s x okW okS okS okX)
        hpQx = trFiber tp @(TriPair (TriQuad w s s x) x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX)
        p12WSX = proj12SetFun @w @s @x @okW @okS @okX
        p13WSX = proj13SetFun @w @s @x @okW @okS @okX
        p23WSX = proj23SetFun @w @s @x @okW @okS @okX
        dfWX = diagFstSetFun @w @x @okW @okX
        dfWS = diagFstSetFun @w @s @okW @okS
        dfSX = diagFstSetFun @s @x @okS @okX
        dsWS = diagSndSetFun @w @s @okW @okS
        fstWS = fstSetFun @w @s @okW @okS
        fstWX = fstSetFun @w @x @okW @okX
        sndWX = sndSetFun @w @x @okW @okX
        sndSX = sndSetFun @s @x @okS @okX
        p12WWS = proj12SetFun @w @w @s @okW @okW @okS
        p13WWS = proj13SetFun @w @w @s @okW @okW @okS
        p23WWS = proj23SetFun @w @w @s @okW @okW @okS
        p12WSS = proj12SetFun @w @s @s @okW @okS @okS
        p13WSS = proj13SetFun @w @s @s @okW @okS @okS
        p23WSS = proj23SetFun @w @s @s @okW @okS @okS
     in MkTriMor
            { tmDom = objW
            , tmCod = objS
            , tmStrictL = \rDfWS ->
                case (trReidxTot tp @(TriPair w x) @(TriPair w w) @(PairOk w x okW okX) @(PairOk w w okW okW) @(DiagFstRel w x) @eqW dfWX, trReidxTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @_ p12WSX) of
                    (MkSomeTriposPred @dfW rDfW, MkSomeTriposPred rP12Df) ->
                        case trReidxTot tp @(TriTriple w s x) @(TriPair w x) @(TripleOk w s x okW okS okX) @(PairOk w x okW okX) @(Proj13Rel w s x) @dfW p13WSX of
                            MkSomeTriposPred rP13Df ->
                                trExistsAdjBwd
                                    tp
                                    p12WSX
                                    eU
                                    rP12Df
                                    (hpTrans hpWSX (triMeetL tp mrHM) (hpTrans hpWSX (trReidxMono tp p13WSX rH13 rP13Df (tmStrictL morH rDfW)) (preFwd (triReidxSquare tp p13WSX dfWX p12WSX dfWS (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj12Rel MkDiagFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel)) rDfW rP13Df rDfWS rP12Df))))
            , tmStrictR = \rDsWS ->
                case (trReidxTot tp @(TriPair s x) @(TriPair s s) @(PairOk s x okS okX) @(PairOk s s okS okS) @(DiagFstRel s x) @eqS dfSX, trReidxTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @_ p12WSX) of
                    (MkSomeTriposPred @dfS rDfS, MkSomeTriposPred rP12Ds) ->
                        case trReidxTot tp @(TriTriple w s x) @(TriPair s x) @(TripleOk w s x okW okS okX) @(PairOk s x okS okX) @(Proj23Rel w s x) @dfS p23WSX of
                            MkSomeTriposPred rP23Df ->
                                trExistsAdjBwd
                                    tp
                                    p12WSX
                                    eU
                                    rP12Ds
                                    (hpTrans hpWSX (triMeetR tp mrHM) (hpTrans hpWSX (trReidxMono tp p23WSX rM23 rP23Df (tmStrictL morM rDfS)) (preFwd (triReidxSquare tp p23WSX dfSX p12WSX dsWS (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagSndRel) (\_ (MkTriCompRel MkProj12Rel MkDiagSndRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel)) rDfS rP23Df rDsWS rP12Ds))))
            , tmExtL = \rW12 rU13 rU23 mr ->
                -- eqW(w1, w2) /\ (exists x. h(w1, x) /\ m(s, x)) |- exists x. h(w2, x) /\ m(s, x)
                let q123 = q123SetFun @w @w @s @x @okW @okW @okS @okX
                    q134 = q134SetFun @w @w @s @x @okW @okW @okS @okX
                    q234 = q234SetFun @w @w @s @x @okW @okW @okS @okX
                    q124 = q124SetFun @w @w @s @x @okW @okW @okS @okX
                    p12WWX = proj12SetFun @w @w @x @okW @okW @okX
                    p13WWX = proj13SetFun @w @w @x @okW @okW @okX
                    p23WWX = proj23SetFun @w @w @x @okW @okW @okX
                    pbL :: SetPullback (TriTriple w s x) (TriTriple w w s) (TriPair w s) (TriQuad w w s x) (TripleOk w s x okW okS okX) (TripleOk w w s okW okW okS) (PairOk w s okW okS) (QuadOk w w s x okW okW okS okX) (Proj12Rel w s x) (Proj13Rel w w s) (Q134Rel w w s x) (Q123Rel w w s x)
                    pbL =
                        MkSetPullback
                            { spF = p12WSX
                            , spG = p13WWS
                            , spP1 = q134
                            , spP2 = q123
                            , spComm = \_ MkQ134Rel MkQ123Rel MkProj12Rel MkProj13Rel -> Refl
                            , spFill = \(MkTripleOk ow1 os ox) (MkTripleOk _ ow2 _) MkProj12Rel MkProj13Rel -> MkSomePbWitness (MkQuadOk ow1 ow2 os ox) MkQ134Rel MkQ123Rel
                            }
                 in case (trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w w s x) @hm q134, trReidxTot tp @(TriQuad w w s x) @(TriTriple w w s) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w s okW okW okS) @(Q123Rel w w s x) @_ q123, trReidxTot tp @(TriQuad w w s x) @(TriTriple w w s) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w s okW okW okS) @(Q123Rel w w s x) @_ q123) of
                        (MkSomeTriposPred @q134HM rQ134HM, MkSomeTriposPred @qW12 rQW12, MkSomeTriposPred rQU23) ->
                            case (trExistsTot tp @(TriQuad w w s x) @(TriTriple w w s) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w s okW okW okS) @(Q123Rel w w s x) @q134HM q123, hpMeet hpQwwsx (allOk @qW12) (allOk @q134HM)) of
                                (MkSomeTriposPred @exQ134 eQ134, MkSomeMeet @mQ _ mrQ _) ->
                                    case (hpMeet hpWWS (allOk @_) (allOk @exQ134), trExistsTot tp @(TriQuad w w s x) @(TriTriple w w s) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w s okW okW okS) @(Q123Rel w w s x) @mQ q123) of
                                        (MkSomeMeet _ mrWEx _, MkSomeTriposPred eMQ) ->
                                            case (trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w w s x) @h13 q134, trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w w s x) @m23 q134, trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q234Rel w w s x) @h13 q234, trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q234Rel w w s x) @m23 q234, trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q234Rel w w s x) @hm q234) of
                                                (MkSomeTriposPred @qh1 rQH1, MkSomeTriposPred @qm1 rQM1, MkSomeTriposPred @qh2 rQH2, MkSomeTriposPred @qm2 rQM2, MkSomeTriposPred rQ234HM) ->
                                                    case (hpMeet hpQwwsx (allOk @qh1) (allOk @qm1), hpMeet hpQwwsx (allOk @qh2) (allOk @qm2), trReidxTot tp @(TriTriple w w x) @(TriPair w w) @(TripleOk w w x okW okW okX) @(PairOk w w okW okW) @(Proj12Rel w w x) @eqW p12WWX, trReidxTot tp @(TriTriple w w x) @(TriPair w x) @(TripleOk w w x okW okW okX) @(PairOk w x okW okX) @(Proj13Rel w w x) @relH p13WWX, trReidxTot tp @(TriTriple w w x) @(TriPair w x) @(TripleOk w w x okW okW okX) @(PairOk w x okW okX) @(Proj23Rel w w x) @relH p23WWX) of
                                                        (MkSomeMeet _ mrQH1 _, MkSomeMeet _ mrQH2 _, MkSomeTriposPred @wwxW rWWXW, MkSomeTriposPred @wwxH1 rWWXH1, MkSomeTriposPred @wwxH2 rWWXH2) ->
                                                            case hpMeet (trFiber tp @(TriTriple w w x) @(TripleOk w w x okW okW okX)) (allOk @wwxW) (allOk @wwxH1) of
                                                                MkSomeMeet @mWWX _ mrWWX _ ->
                                                                    case (trReidxTot tp @(TriQuad w w s x) @(TriTriple w w x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w x okW okW okX) @(Q124Rel w w s x) @wwxW q124, trReidxTot tp @(TriQuad w w s x) @(TriTriple w w x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w x okW okW okX) @(Q124Rel w w s x) @wwxH1 q124, trReidxTot tp @(TriQuad w w s x) @(TriTriple w w x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w x okW okW okX) @(Q124Rel w w s x) @wwxH2 q124, trReidxTot tp @(TriQuad w w s x) @(TriTriple w w x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w w x okW okW okX) @(Q124Rel w w s x) @mWWX q124, trReidxTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @relU p12WSX) of
                                                                        (MkSomeTriposPred @qa rQA, MkSomeTriposPred @qb rQB, MkSomeTriposPred rQC, MkSomeTriposPred rQMWWX, MkSomeTriposPred @p12U rP12U) ->
                                                                            case (hpMeet hpQwwsx (allOk @qa) (allOk @qb), trReidxTot tp @(TriQuad w w s x) @(TriTriple w s x) @(QuadOk w w s x okW okW okS okX) @(TripleOk w s x okW okS okX) @(Q234Rel w w s x) @p12U q234) of
                                                                                (MkSomeMeet _ mrAB _, MkSomeTriposPred rQ234U) ->
                                                                                    let toExQ = hpTrans hpWWS (triMeetR tp mr) (preBwd (trBCExists tp pbL rQ134HM eQ134 eU rU13))
                                                                                        toFrob = hpTrans hpWWS (triMeetIntro tp mrWEx (triMeetL tp mr) toExQ) (preBwd (triposFrobenius tp q123 rQW12 (hpMeetSpec hpQwwsx mrQ) eMQ eQ134 (hpMeetSpec hpWWS mrWEx)))
                                                                                        split1 = hpTrans hpQwwsx (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q134 mrHM rQH1 rQM1 rQ134HM mrQH1))
                                                                                        toQA = hpTrans hpQwwsx (triMeetL tp mrQ) (preFwd (triReidxSquare tp q123 p12WWS q124 p12WWX (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj12Rel)) rW12 rQW12 rWWXW rQA))
                                                                                        toQB = hpTrans hpQwwsx split1 (hpTrans hpQwwsx (triMeetL tp mrQH1) (preFwd (triReidxSquare tp q134 p13WSX q124 p13WWX (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel)) rH13 rQH1 rWWXH1 rQB)))
                                                                                        toQH2 = hpTrans hpQwwsx (hpTrans hpQwwsx (triMeetIntro tp mrAB toQA toQB) (preBwd (triReidxMeetEq tp q124 mrWWX rQA rQB rQMWWX mrAB))) (hpTrans hpQwwsx (trReidxMono tp q124 rQMWWX rQC (tmExtL morH rWWXW rWWXH1 rWWXH2 mrWWX)) (preFwd (triReidxSquare tp q124 p23WWX q234 p13WSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj23Rel)) rWWXH2 rQC rH13 rQH2)))
                                                                                        toQM2 = hpTrans hpQwwsx split1 (hpTrans hpQwwsx (triMeetR tp mrQH1) (preFwd (triReidxSquare tp q134 p23WSX q234 p23WSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel) (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQ134Rel MkProj23Rel)) rM23 rQM1 rM23 rQM2)))
                                                                                        toQ234HM = hpTrans hpQwwsx (triMeetIntro tp mrQH2 toQH2 toQM2) (preBwd (triReidxMeetEq tp q234 mrHM rQH2 rQM2 rQ234HM mrQH2))
                                                                                        step = hpTrans hpQwwsx toQ234HM (hpTrans hpQwwsx (trReidxMono tp q234 rQ234HM rQ234U (trExistsAdjFwd tp p12WSX eU rP12U (hpRefl (trFiber tp @(TriPair w s) @(PairOk w s okW okS)) (allOk @relU)))) (preFwd (triReidxSquare tp q234 p12WSX q123 p23WWS (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel)) rP12U rQ234U rU23 rQU23)))
                                                                                     in hpTrans hpWWS toFrob (trExistsAdjBwd tp q123 eMQ rQU23 step)
            , tmExtR = \rU12 rS23 rU13 mr ->
                -- (exists x. h(w, x) /\ m(s1, x)) /\ eqS(s1, s2) |- exists x. h(w, x) /\ m(s2, x)
                let q123 = q123SetFun @w @s @s @x @okW @okS @okS @okX
                    q124 = q124SetFun @w @s @s @x @okW @okS @okS @okX
                    q134 = q134SetFun @w @s @s @x @okW @okS @okS @okX
                    q234 = q234SetFun @w @s @s @x @okW @okS @okS @okX
                    p12SSX = proj12SetFun @s @s @x @okS @okS @okX
                    p13SSX = proj13SetFun @s @s @x @okS @okS @okX
                    p23SSX = proj23SetFun @s @s @x @okS @okS @okX
                    pbR :: SetPullback (TriTriple w s x) (TriTriple w s s) (TriPair w s) (TriQuad w s s x) (TripleOk w s x okW okS okX) (TripleOk w s s okW okS okS) (PairOk w s okW okS) (QuadOk w s s x okW okS okS okX) (Proj12Rel w s x) (Proj12Rel w s s) (Q124Rel w s s x) (Q123Rel w s s x)
                    pbR =
                        MkSetPullback
                            { spF = p12WSX
                            , spG = p12WSS
                            , spP1 = q124
                            , spP2 = q123
                            , spComm = \_ MkQ124Rel MkQ123Rel MkProj12Rel MkProj12Rel -> Refl
                            , spFill = \(MkTripleOk ow os1 ox) (MkTripleOk _ _ os2) MkProj12Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ow os1 os2 ox) MkQ124Rel MkQ123Rel
                            }
                 in case (trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @hm q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @_ q123, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @_ q123) of
                        (MkSomeTriposPred @q124HM rQ124HM, MkSomeTriposPred @qS23 rQS23, MkSomeTriposPred rQU13) ->
                            case (trExistsTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @q124HM q123, hpMeet hpQwssx (allOk @qS23) (allOk @q124HM)) of
                                (MkSomeTriposPred @exQ124 eQ124, MkSomeMeet @mQ _ mrQ _) ->
                                    case (hpMeet hpWSS (allOk @_) (allOk @exQ124), trExistsTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @mQ q123) of
                                        (MkSomeMeet _ mrSEx _, MkSomeTriposPred eMQ) ->
                                            case (trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @h13 q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @m23 q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @h13 q134, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @m23 q134, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @hm q134) of
                                                (MkSomeTriposPred @qh1 rQH1, MkSomeTriposPred @qm1 rQM1, MkSomeTriposPred @qh2 rQH2, MkSomeTriposPred @qm2 rQM2, MkSomeTriposPred rQ134HM) ->
                                                    case (hpMeet hpQwssx (allOk @qh1) (allOk @qm1), hpMeet hpQwssx (allOk @qh2) (allOk @qm2), trReidxTot tp @(TriTriple s s x) @(TriPair s s) @(TripleOk s s x okS okS okX) @(PairOk s s okS okS) @(Proj12Rel s s x) @eqS p12SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj13Rel s s x) @relM p13SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj23Rel s s x) @relM p23SSX) of
                                                        (MkSomeMeet _ mrQH1 _, MkSomeMeet _ mrQH2 _, MkSomeTriposPred @ssxS rSSXS, MkSomeTriposPred @ssxM1 rSSXM1, MkSomeTriposPred @ssxM2 rSSXM2) ->
                                                            case hpMeet (trFiber tp @(TriTriple s s x) @(TripleOk s s x okS okS okX)) (allOk @ssxS) (allOk @ssxM1) of
                                                                MkSomeMeet @mSSX _ mrSSX _ ->
                                                                    case (trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q234Rel w s s x) @ssxS q234, trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q234Rel w s s x) @ssxM1 q234, trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q234Rel w s s x) @ssxM2 q234, trReidxTot tp @(TriQuad w s s x) @(TriTriple s s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk s s x okS okS okX) @(Q234Rel w s s x) @mSSX q234, trReidxTot tp @(TriTriple w s x) @(TriPair w s) @(TripleOk w s x okW okS okX) @(PairOk w s okW okS) @(Proj12Rel w s x) @relU p12WSX) of
                                                                        (MkSomeTriposPred @qa rQA, MkSomeTriposPred @qb rQB, MkSomeTriposPred rQC, MkSomeTriposPred rQMSSX, MkSomeTriposPred @p12U rP12U) ->
                                                                            case (hpMeet hpQwssx (allOk @qa) (allOk @qb), trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q134Rel w s s x) @p12U q134) of
                                                                                (MkSomeMeet _ mrAB _, MkSomeTriposPred rQ134U) ->
                                                                                    let toExQ = hpTrans hpWSS (triMeetL tp mr) (preBwd (trBCExists tp pbR rQ124HM eQ124 eU rU12))
                                                                                        toFrob = hpTrans hpWSS (triMeetIntro tp mrSEx (triMeetR tp mr) toExQ) (preBwd (triposFrobenius tp q123 rQS23 (hpMeetSpec hpQwssx mrQ) eMQ eQ124 (hpMeetSpec hpWSS mrSEx)))
                                                                                        split1 = hpTrans hpQwssx (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q124 mrHM rQH1 rQM1 rQ124HM mrQH1))
                                                                                        toQA = hpTrans hpQwssx (triMeetL tp mrQ) (preFwd (triReidxSquare tp q123 p23WSS q234 p12SSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel)) rS23 rQS23 rSSXS rQA))
                                                                                        toQB = hpTrans hpQwssx split1 (hpTrans hpQwssx (triMeetR tp mrQH1) (preFwd (triReidxSquare tp q124 p23WSX q234 p13SSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj23Rel)) rM23 rQM1 rSSXM1 rQB)))
                                                                                        toQM2 = hpTrans hpQwssx (hpTrans hpQwssx (triMeetIntro tp mrAB toQA toQB) (preBwd (triReidxMeetEq tp q234 mrSSX rQA rQB rQMSSX mrAB))) (hpTrans hpQwssx (trReidxMono tp q234 rQMSSX rQC (tmExtL morM rSSXS rSSXM1 rSSXM2 mrSSX)) (preFwd (triReidxSquare tp q234 p23SSX q134 p23WSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel)) rSSXM2 rQC rM23 rQM2)))
                                                                                        toQH2 = hpTrans hpQwssx split1 (hpTrans hpQwssx (triMeetL tp mrQH1) (preFwd (triReidxSquare tp q124 p13WSX q134 p13WSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel)) rH13 rQH1 rH13 rQH2)))
                                                                                        toQ134HM = hpTrans hpQwssx (triMeetIntro tp mrQH2 toQH2 toQM2) (preBwd (triReidxMeetEq tp q134 mrHM rQH2 rQM2 rQ134HM mrQH2))
                                                                                        step = hpTrans hpQwssx toQ134HM (hpTrans hpQwssx (trReidxMono tp q134 rQ134HM rQ134U (trExistsAdjFwd tp p12WSX eU rP12U (hpRefl (trFiber tp @(TriPair w s) @(PairOk w s okW okS)) (allOk @relU)))) (preFwd (triReidxSquare tp q134 p12WSX q123 p13WSS (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel)) rP12U rQ134U rU13 rQU13)))
                                                                                     in hpTrans hpWSS toFrob (trExistsAdjBwd tp q123 eMQ rQU13 step)
            , tmSingleVal = \rU12 rU13 rS23 mr ->
                -- relU(w, s1) /\ relU(w, s2) |- eqS(s1, s2)
                let q123 = q123SetFun @w @s @s @x @okW @okS @okS @okX
                    q124 = q124SetFun @w @s @s @x @okW @okS @okS @okX
                    q13 = q13SetFun'
                    fstQx = fstSetFun @(TriQuad w s s x) @x @(QuadOk w s s x okW okS okS okX) @okX
                    qxWS2X2 :: SetFun (TriPair (TriQuad w s s x) x) (TriTriple w s x) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (TripleOk w s x okW okS okX) (QxWS2X2Rel w s x)
                    qxWS2X2 = MkSetFun (\(MkPairOk (MkQuadOk ow _ os2 _) ox2) -> MkSomeRelOut (MkTripleOk ow os2 ox2) MkQxWS2X2Rel) (\_ MkQxWS2X2Rel MkQxWS2X2Rel -> Refl) (\(MkPairOk (MkQuadOk ow _ os2 _) ox2) MkQxWS2X2Rel -> MkTripleOk ow os2 ox2)
                    qxWX1X2 :: SetFun (TriPair (TriQuad w s s x) x) (TriTriple w x x) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (TripleOk w x x okW okX okX) (QxWX1X2Rel w s x)
                    qxWX1X2 = MkSetFun (\(MkPairOk (MkQuadOk ow _ _ ox1) ox2) -> MkSomeRelOut (MkTripleOk ow ox1 ox2) MkQxWX1X2Rel) (\_ MkQxWX1X2Rel MkQxWX1X2Rel -> Refl) (\(MkPairOk (MkQuadOk ow _ _ ox1) ox2) MkQxWX1X2Rel -> MkTripleOk ow ox1 ox2)
                    qxS1X1X2 :: SetFun (TriPair (TriQuad w s s x) x) (TriTriple s x x) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (TripleOk s x x okS okX okX) (QxS1X1X2Rel w s x)
                    qxS1X1X2 = MkSetFun (\(MkPairOk (MkQuadOk _ os1 _ ox1) ox2) -> MkSomeRelOut (MkTripleOk os1 ox1 ox2) MkQxS1X1X2Rel) (\_ MkQxS1X1X2Rel MkQxS1X1X2Rel -> Refl) (\(MkPairOk (MkQuadOk _ os1 _ ox1) ox2) MkQxS1X1X2Rel -> MkTripleOk os1 ox1 ox2)
                    qxS1S2X2 :: SetFun (TriPair (TriQuad w s s x) x) (TriTriple s s x) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (TripleOk s s x okS okS okX) (QxS1S2X2Rel w s x)
                    qxS1S2X2 = MkSetFun (\(MkPairOk (MkQuadOk _ os1 os2 _) ox2) -> MkSomeRelOut (MkTripleOk os1 os2 ox2) MkQxS1S2X2Rel) (\_ MkQxS1S2X2Rel MkQxS1S2X2Rel -> Refl) (\(MkPairOk (MkQuadOk _ os1 os2 _) ox2) MkQxS1S2X2Rel -> MkTripleOk os1 os2 ox2)
                    pb1 :: SetPullback (TriTriple w s x) (TriTriple w s s) (TriPair w s) (TriQuad w s s x) (TripleOk w s x okW okS okX) (TripleOk w s s okW okS okS) (PairOk w s okW okS) (QuadOk w s s x okW okS okS okX) (Proj12Rel w s x) (Proj12Rel w s s) (Q124Rel w s s x) (Q123Rel w s s x)
                    pb1 =
                        MkSetPullback
                            { spF = p12WSX
                            , spG = p12WSS
                            , spP1 = q124
                            , spP2 = q123
                            , spComm = \_ MkQ124Rel MkQ123Rel MkProj12Rel MkProj12Rel -> Refl
                            , spFill = \(MkTripleOk ow os1 ox1) (MkTripleOk _ _ os2) MkProj12Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ow os1 os2 ox1) MkQ124Rel MkQ123Rel
                            }
                    pb2 :: SetPullback (TriTriple w s x) (TriQuad w s s x) (TriPair w s) (TriPair (TriQuad w s s x) x) (TripleOk w s x okW okS okX) (QuadOk w s s x okW okS okS okX) (PairOk w s okW okS) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (Proj12Rel w s x) (Q13Rel' w s x) (QxWS2X2Rel w s x) (FstRel (TriQuad w s s x) x)
                    pb2 =
                        MkSetPullback
                            { spF = p12WSX
                            , spG = q13
                            , spP1 = qxWS2X2
                            , spP2 = fstQx
                            , spComm = \_ MkQxWS2X2Rel MkFstRel MkProj12Rel MkQ13Rel' -> Refl
                            , spFill = \(MkTripleOk ow os2 ox2) (MkQuadOk _ os1 _ ox1) MkProj12Rel MkQ13Rel' -> MkSomePbWitness (MkPairOk (MkQuadOk ow os1 os2 ox1) ox2) MkQxWS2X2Rel MkFstRel
                            }
                 in case (trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @hm q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @_ q123, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @_ q123, trReidxTot tp @(TriQuad w s s x) @(TriPair w s) @(QuadOk w s s x okW okS okS okX) @(PairOk w s okW okS) @(Q13Rel' w s x) @relU q13) of
                        (MkSomeTriposPred @q124HM rQ124HM, MkSomeTriposPred @qU13 rQU13, MkSomeTriposPred @qS23 rQS23, MkSomeTriposPred rQ13U) ->
                            case (trExistsTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @q124HM q123, hpMeet hpQwssx (allOk @qU13) (allOk @q124HM)) of
                                (MkSomeTriposPred @exQ124 eQ124, MkSomeMeet @mQ1 _ mrQ1 _) ->
                                    case (hpMeet hpWSS (allOk @_) (allOk @exQ124), trExistsTot tp @(TriQuad w s s x) @(TriTriple w s s) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s s okW okS okS) @(Q123Rel w s s x) @mQ1 q123, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w s x okW okS okX) @(QxWS2X2Rel w s x) @hm qxWS2X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @q124HM fstQx, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @qS23 fstQx) of
                                        (MkSomeMeet _ mrUEx _, MkSomeTriposPred eMQ1, MkSomeTriposPred @qxHM2 rQxHM2, MkSomeTriposPred @qxHM1 rQxHM1, MkSomeTriposPred rQxS23) ->
                                            case (trExistsTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @qxHM2 fstQx, hpMeet hpQx (allOk @qxHM1) (allOk @qxHM2)) of
                                                (MkSomeTriposPred @exQx2 eQx2, MkSomeMeet @mQx _ mrQx _) ->
                                                    case (hpMeet hpQwssx (allOk @q124HM) (allOk @exQx2), trExistsTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @mQx fstQx) of
                                                        (MkSomeMeet _ mrQ1Ex2 _, MkSomeTriposPred eMQx) ->
                                                            -- Now inside hpQx: qxHM1 /\ qxHM2 |- qxS23!
                                                            let p12WXX = proj12SetFun @w @x @x @okW @okX @okX
                                                                p13WXX = proj13SetFun @w @x @x @okW @okX @okX
                                                                p23WXX = proj23SetFun @w @x @x @okW @okX @okX
                                                                p12SXX = proj12SetFun @s @x @x @okS @okX @okX
                                                                p13SXX = proj13SetFun @s @x @x @okS @okX @okX
                                                                p23SXX = proj23SetFun @s @x @x @okS @okX @okX
                                                                p12SSX = proj12SetFun @s @s @x @okS @okS @okX
                                                                p13SSX = proj13SetFun @s @s @x @okS @okS @okX
                                                                p23SSX = proj23SetFun @s @s @x @okS @okS @okX
                                                                stepQx =
                                                                    case (trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @h13 q124, trReidxTot tp @(TriQuad w s s x) @(TriTriple w s x) @(QuadOk w s s x okW okS okS okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s s x) @m23 q124, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w s x okW okS okX) @(QxWS2X2Rel w s x) @h13 qxWS2X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w s x okW okS okX) @(QxWS2X2Rel w s x) @m23 qxWS2X2) of
                                                                        (MkSomeTriposPred @qh1 rQH1, MkSomeTriposPred @qm1 rQM1, MkSomeTriposPred @qxH2 rQxH2, MkSomeTriposPred @qxM2 rQxM2) ->
                                                                            case (hpMeet hpQwssx (allOk @qh1) (allOk @qm1), hpMeet hpQx (allOk @qxH2) (allOk @qxM2), trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @qh1 fstQx, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @qm1 fstQx) of
                                                                                (MkSomeMeet @mQ1HM _ mrQ1HM _, MkSomeMeet _ mrQx2HM _, MkSomeTriposPred @qxH1 rQxH1, MkSomeTriposPred @qxM1 rQxM1) ->
                                                                                    case (hpMeet hpQx (allOk @qxH1) (allOk @qxM1), trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriQuad w s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(QuadOk w s s x okW okS okS okX) @(FstRel (TriQuad w s s x) x) @mQ1HM fstQx, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relH p12WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relH p13WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX) of
                                                                                        (MkSomeMeet _ mrQx1HM _, MkSomeTriposPred rQxM1HM, MkSomeTriposPred @wxx1 rWXX1, MkSomeTriposPred @wxx2 rWXX2, MkSomeTriposPred @wxxE rWXXE) ->
                                                                                            case (hpMeet (trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)) (allOk @wxx1) (allOk @wxx2), trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj12Rel s x x) @relM p12SXX, trReidxTot tp @(TriTriple s x x) @(TriPair x x) @(TripleOk s x x okS okX okX) @(PairOk x x okX okX) @(Proj23Rel s x x) @eqX p23SXX, trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj13Rel s x x) @relM p13SXX) of
                                                                                                (MkSomeMeet @mWXX _ mrWXX _, MkSomeTriposPred @sxxM1 rSXXM1, MkSomeTriposPred @sxxE rSXXE, MkSomeTriposPred @sxxM2 rSXXM2) ->
                                                                                                    case (hpMeet (trFiber tp @(TriTriple s x x) @(TripleOk s x x okS okX okX)) (allOk @sxxM1) (allOk @sxxE), trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj13Rel s s x) @relM p13SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s x) @(TripleOk s s x okS okS okX) @(PairOk s x okS okX) @(Proj23Rel s s x) @relM p23SSX, trReidxTot tp @(TriTriple s s x) @(TriPair s s) @(TripleOk s s x okS okS okX) @(PairOk s s okS okS) @(Proj12Rel s s x) @eqS p12SSX) of
                                                                                                        (MkSomeMeet @mSXX _ mrSXX _, MkSomeTriposPred @ssx1 rSSX1, MkSomeTriposPred @ssx2 rSSX2, MkSomeTriposPred @ssxE rSSXE) ->
                                                                                                            case hpMeet (trFiber tp @(TriTriple s s x) @(TripleOk s s x okS okS okX)) (allOk @ssx1) (allOk @ssx2) of
                                                                                                                MkSomeMeet @mSSX _ mrSSX _ ->
                                                                                                                    case (trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w x x okW okX okX) @(QxWX1X2Rel w s x) @wxx1 qxWX1X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w x x okW okX okX) @(QxWX1X2Rel w s x) @wxx2 qxWX1X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w x x okW okX okX) @(QxWX1X2Rel w s x) @wxxE qxWX1X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w x x okW okX okX) @(QxWX1X2Rel w s x) @mWXX qxWX1X2) of
                                                                                                                        (MkSomeTriposPred @a1 ra1, MkSomeTriposPred @a2 ra2, MkSomeTriposPred rAE, MkSomeTriposPred rAM) ->
                                                                                                                            case (hpMeet hpQx (allOk @a1) (allOk @a2), trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s x x okS okX okX) @(QxS1X1X2Rel w s x) @sxxM1 qxS1X1X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s x x okS okX okX) @(QxS1X1X2Rel w s x) @sxxE qxS1X1X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s x x okS okX okX) @(QxS1X1X2Rel w s x) @sxxM2 qxS1X1X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s x x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s x x okS okX okX) @(QxS1X1X2Rel w s x) @mSXX qxS1X1X2) of
                                                                                                                                (MkSomeMeet _ mrA _, MkSomeTriposPred @b1 rb1, MkSomeTriposPred @b2 rb2, MkSomeTriposPred rBOut, MkSomeTriposPred rBM) ->
                                                                                                                                    case (hpMeet hpQx (allOk @b1) (allOk @b2), trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s s x okS okS okX) @(QxS1S2X2Rel w s x) @ssx1 qxS1S2X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s s x okS okS okX) @(QxS1S2X2Rel w s x) @ssx2 qxS1S2X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s s x okS okS okX) @(QxS1S2X2Rel w s x) @ssxE qxS1S2X2, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple s s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk s s x okS okS okX) @(QxS1S2X2Rel w s x) @mSSX qxS1S2X2) of
                                                                                                                                        (MkSomeMeet _ mrB _, MkSomeTriposPred @c1 rc1, MkSomeTriposPred @c2 rc2, MkSomeTriposPred rCE, MkSomeTriposPred rCM) ->
                                                                                                                                            case (hpMeet hpQx (allOk @c1) (allOk @c2), trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w s x okW okS okX) @(QxWS1X1Rel w s x) @h13 qxWS1X1, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w s x) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w s x okW okS okX) @(QxWS1X1Rel w s x) @m23 qxWS1X1, trReidxTot tp @(TriPair (TriQuad w s s x) x) @(TriTriple w s s) @(PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) @(TripleOk w s s okW okS okS) @(QxWSSRel w s x) @_ qxWSS) of
                                                                                                                                                (MkSomeMeet _ mrC _, MkSomeTriposPred rQxH1', MkSomeTriposPred rQxM1', MkSomeTriposPred rQxWSS) ->
                                                                                                                                                    let splitQx1 = hpTrans hpQx (triMeetL tp mrQx) (hpTrans hpQx (trReidxMono tp fstQx rQxHM1 rQxM1HM (preFwd (triReidxMeetEq tp q124 mrHM rQH1 rQM1 rQ124HM mrQ1HM))) (preFwd (triReidxMeetEq tp fstQx mrQ1HM rQxH1 rQxM1 rQxM1HM mrQx1HM)))
                                                                                                                                                        splitQx2 = hpTrans hpQx (triMeetR tp mrQx) (preFwd (triReidxMeetEq tp qxWS2X2 mrHM rQxH2 rQxM2 rQxHM2 mrQx2HM))
                                                                                                                                                        toA1 = hpTrans hpQx splitQx1 (hpTrans hpQx (triMeetL tp mrQx1HM) (hpTrans hpQx (preBwd (triReidxCompExt tp fstQx q124 qxWS1X1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkQxWS1X1Rel -> MkTriCompRel MkFstRel MkQ124Rel) (\_ (MkTriCompRel MkFstRel MkQ124Rel) -> MkQxWS1X1Rel)) rQH1 rQxH1 rQxH1')) (preFwd (triReidxSquare tp qxWS1X1 p13WSX qxWX1X2 p12WXX (MkSetFunExtEq (\_ (MkTriCompRel MkQxWS1X1Rel MkProj13Rel) -> MkTriCompRel MkQxWX1X2Rel MkProj12Rel) (\_ (MkTriCompRel MkQxWX1X2Rel MkProj12Rel) -> MkTriCompRel MkQxWS1X1Rel MkProj13Rel)) rH13 rQxH1' rWXX1 ra1))))
                                                                                                                                                        toA2 = hpTrans hpQx splitQx2 (hpTrans hpQx (triMeetL tp mrQx2HM) (preFwd (triReidxSquare tp qxWS2X2 p13WSX qxWX1X2 p13WXX (MkSetFunExtEq (\_ (MkTriCompRel MkQxWS2X2Rel MkProj13Rel) -> MkTriCompRel MkQxWX1X2Rel MkProj13Rel) (\_ (MkTriCompRel MkQxWX1X2Rel MkProj13Rel) -> MkTriCompRel MkQxWS2X2Rel MkProj13Rel)) rH13 rQxH2 rWXX2 ra2)))
                                                                                                                                                        toAE = hpTrans hpQx (hpTrans hpQx (triMeetIntro tp mrA toA1 toA2) (preBwd (triReidxMeetEq tp qxWX1X2 mrWXX ra1 ra2 rAM mrA))) (trReidxMono tp qxWX1X2 rAM rAE (tmSingleVal morH rWXX1 rWXX2 rWXXE mrWXX))
                                                                                                                                                        toB1 = hpTrans hpQx splitQx1 (hpTrans hpQx (triMeetR tp mrQx1HM) (hpTrans hpQx (preBwd (triReidxCompExt tp fstQx q124 qxWS1X1 (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkQxWS1X1Rel -> MkTriCompRel MkFstRel MkQ124Rel) (\_ (MkTriCompRel MkFstRel MkQ124Rel) -> MkQxWS1X1Rel)) rQM1 rQxM1 rQxM1')) (preFwd (triReidxSquare tp qxWS1X1 p23WSX qxS1X1X2 p12SXX (MkSetFunExtEq (\_ (MkTriCompRel MkQxWS1X1Rel MkProj23Rel) -> MkTriCompRel MkQxS1X1X2Rel MkProj12Rel) (\_ (MkTriCompRel MkQxS1X1X2Rel MkProj12Rel) -> MkTriCompRel MkQxWS1X1Rel MkProj23Rel)) rM23 rQxM1' rSXXM1 rb1))))
                                                                                                                                                        toB2 = hpTrans hpQx toAE (preFwd (triReidxSquare tp qxWX1X2 p23WXX qxS1X1X2 p23SXX (MkSetFunExtEq (\_ (MkTriCompRel MkQxWX1X2Rel MkProj23Rel) -> MkTriCompRel MkQxS1X1X2Rel MkProj23Rel) (\_ (MkTriCompRel MkQxS1X1X2Rel MkProj23Rel) -> MkTriCompRel MkQxWX1X2Rel MkProj23Rel)) rWXXE rAE rSXXE rb2))
                                                                                                                                                        toC1 = hpTrans hpQx (hpTrans hpQx (triMeetIntro tp mrB toB1 toB2) (preBwd (triReidxMeetEq tp qxS1X1X2 mrSXX rb1 rb2 rBM mrB))) (hpTrans hpQx (trReidxMono tp qxS1X1X2 rBM rBOut (tmExtR morM rSXXM1 rSXXE rSXXM2 mrSXX)) (preFwd (triReidxSquare tp qxS1X1X2 p13SXX qxS1S2X2 p13SSX (MkSetFunExtEq (\_ (MkTriCompRel MkQxS1X1X2Rel MkProj13Rel) -> MkTriCompRel MkQxS1S2X2Rel MkProj13Rel) (\_ (MkTriCompRel MkQxS1S2X2Rel MkProj13Rel) -> MkTriCompRel MkQxS1X1X2Rel MkProj13Rel)) rSXXM2 rBOut rSSX1 rc1)))
                                                                                                                                                        toC2 = hpTrans hpQx splitQx2 (hpTrans hpQx (triMeetR tp mrQx2HM) (preFwd (triReidxSquare tp qxWS2X2 p23WSX qxS1S2X2 p23SSX (MkSetFunExtEq (\_ (MkTriCompRel MkQxWS2X2Rel MkProj23Rel) -> MkTriCompRel MkQxS1S2X2Rel MkProj23Rel) (\_ (MkTriCompRel MkQxS1S2X2Rel MkProj23Rel) -> MkTriCompRel MkQxWS2X2Rel MkProj23Rel)) rM23 rQxM2 rSSX2 rc2)))
                                                                                                                                                        toCE = hpTrans hpQx (hpTrans hpQx (triMeetIntro tp mrC toC1 toC2) (preBwd (triReidxMeetEq tp qxS1S2X2 mrSSX rc1 rc2 rCM mrC))) (trReidxMono tp qxS1S2X2 rCM rCE (injM rSSX1 rSSX2 rSSXE mrSSX))
                                                                                                                                                     in hpTrans hpQx toCE (hpTrans hpQx (preFwd (triReidxSquare tp qxS1S2X2 p12SSX qxWSS p23WSS (MkSetFunExtEq (\_ (MkTriCompRel MkQxS1S2X2Rel MkProj12Rel) -> MkTriCompRel MkQxWSSRel MkProj23Rel) (\_ (MkTriCompRel MkQxWSSRel MkProj23Rel) -> MkTriCompRel MkQxS1S2X2Rel MkProj12Rel)) rSSXE rCE rS23 rQxWSS)) (preFwd (triReidxCompExt tp fstQx q123 qxWSS (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkQxWSSRel -> MkTriCompRel MkFstRel MkQ123Rel) (\_ (MkTriCompRel MkFstRel MkQ123Rel) -> MkQxWSSRel)) rQS23 rQxS23 rQxWSS)))
                                                                -- Lift stepQx along fstQx (pb2) then q123 (pb1)!
                                                                toExQ1 = hpTrans hpWSS (triMeetL tp mr) (preBwd (trBCExists tp pb1 rQ124HM eQ124 eU rU12))
                                                                toFrob1 = hpTrans hpWSS (triMeetIntro tp mrUEx (triMeetR tp mr) toExQ1) (preBwd (triposFrobenius tp q123 rQU13 (hpMeetSpec hpQwssx mrQ1) eMQ1 eQ124 (hpMeetSpec hpWSS mrUEx)))
                                                                toExQx2 = hpTrans hpQwssx (triMeetL tp mrQ1) (hpTrans hpQwssx (preBwd (triReidxCompExt tp q123 p13WSS q13 (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ13Rel' -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkQ13Rel')) rU13 rQU13 rQ13U)) (preBwd (trBCExists tp pb2 rQxHM2 eQx2 eU rQ13U)))
                                                                toFrob2 = hpTrans hpQwssx (triMeetIntro tp mrQ1Ex2 (triMeetR tp mrQ1) toExQx2) (preBwd (triposFrobenius tp fstQx rQxHM1 (hpMeetSpec hpQx mrQx) eMQx eQx2 (hpMeetSpec hpQwssx mrQ1Ex2)))
                                                                stepQ = hpTrans hpQwssx toFrob2 (trExistsAdjBwd tp fstQx eMQx rQxS23 stepQx)
                                                             in hpTrans hpWSS toFrob1 (trExistsAdjBwd tp q123 eMQ1 rQS23 stepQ)
            , tmTotal = \rDiagW eU' ->
                -- eqW(w, w) |- exists x. h(w, x) |- exists x. h(w, x) /\ imgM(x) <=> exists s. exists x. h(w, x) /\ m(s, x)
                let p1WSX :: SetFun (TriTriple w s x) w (TripleOk w s x okW okS okX) okW (P1WSXRel w s x)
                    p1WSX = MkSetFun (\(MkTripleOk ow _ _) -> MkSomeRelOut ow MkP1WSXRel) (\_ MkP1WSXRel MkP1WSXRel -> Refl) (\(MkTripleOk ow _ _) MkP1WSXRel -> ow)
                    pbTot :: SetPullback (TriPair s x) (TriPair w x) x (TriTriple w s x) (PairOk s x okS okX) (PairOk w x okW okX) okX (TripleOk w s x okW okS okX) (SndRel s x) (SndRel w x) (Proj23Rel w s x) (Proj13Rel w s x)
                    pbTot =
                        MkSetPullback
                            { spF = sndSX
                            , spG = sndWX
                            , spP1 = p23WSX
                            , spP2 = p13WSX
                            , spComm = \_ MkProj23Rel MkProj13Rel MkSndRel MkSndRel -> Refl
                            , spFill = \(MkPairOk os ox) (MkPairOk ow _) MkSndRel MkSndRel -> MkSomePbWitness (MkTripleOk ow os ox) MkProj23Rel MkProj13Rel
                            }
                 in case (trExistsTot tp @(TriPair w x) @w @(PairOk w x okW okX) @okW @(FstRel w x) @relH fstWX, trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @imgM sndWX, trExistsTot tp @(TriTriple w s x) @(TriPair w x) @(TripleOk w s x okW okS okX) @(PairOk w x okW okX) @(Proj13Rel w s x) @m23 p13WSX, trExistsTot tp @(TriTriple w s x) @(TriPair w x) @(TripleOk w s x okW okS okX) @(PairOk w x okW okX) @(Proj13Rel w s x) @hm p13WSX, trExistsTot tp @(TriTriple w s x) @w @(TripleOk w s x okW okS okX) @okW @(P1WSXRel w s x) @hm p1WSX) of
                        (MkSomeTriposPred eH, MkSomeTriposPred rSndImg, MkSomeTriposPred @exM23 eM23, MkSomeTriposPred @exP13HM eP13HM, MkSomeTriposPred eP1HM) ->
                            case (hpMeet hpWX (allOk @relH) (allOk @exM23), trExistsTot tp @(TriPair w x) @w @(PairOk w x okW okX) @okW @(FstRel w x) @exP13HM fstWX) of
                                (MkSomeMeet _ mrHEx _, MkSomeTriposPred eFstEx) ->
                                    let hToImg = triChiHToImg tp rRelTrue chiSp morH spCH spTK eqSq rSndImg
                                        hToExP13 = hpTrans hpWX (triMeetIntro tp mrHEx (hpRefl hpWX (allOk @relH)) (hpTrans hpWX hToImg (preBwd (trBCExists tp pbTot rM23 eM23 eImg rSndImg)))) (preBwd (triposFrobenius tp p13WSX rH13 (hpMeetSpec hpWSX mrHM) eP13HM eM23 (hpMeetSpec hpWX mrHEx)))
                                        eComm1 = triExistsCompExt tp p13WSX fstWX p1WSX (MkSetFunExtEq (\(MkTripleOk _ _ _) MkP1WSXRel -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkP1WSXRel)) eP13HM eFstEx eP1HM
                                        eComm2 = triExistsCompExt tp p12WSX fstWS p1WSX (MkSetFunExtEq (\(MkTripleOk _ _ _) MkP1WSXRel -> MkTriCompRel MkProj12Rel MkFstRel) (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkP1WSXRel)) eU eU' eP1HM
                                     in hpTrans hpW (tmTotal morH rDiagW eH) (hpTrans hpW (triposExistsMono tp fstWX eH eFstEx hToExP13) (hpTrans hpW (preBwd eComm1) (preFwd eComm2)))
            }
  where
    q13SetFun' :: SetFun (TriQuad w s s x) (TriPair w s) (QuadOk w s s x okW okS okS okX) (PairOk w s okW okS) (Q13Rel' w s x)
    q13SetFun' = MkSetFun (\(MkQuadOk ow _ os2 _) -> MkSomeRelOut (MkPairOk ow os2) MkQ13Rel') (\_ MkQ13Rel' MkQ13Rel' -> Refl) (\(MkQuadOk ow _ os2 _) MkQ13Rel' -> MkPairOk ow os2)
    qxWS1X1 :: SetFun (TriPair (TriQuad w s s x) x) (TriTriple w s x) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (TripleOk w s x okW okS okX) (QxWS1X1Rel w s x)
    qxWS1X1 = MkSetFun (\(MkPairOk (MkQuadOk ow os1 _ ox1) _) -> MkSomeRelOut (MkTripleOk ow os1 ox1) MkQxWS1X1Rel) (\_ MkQxWS1X1Rel MkQxWS1X1Rel -> Refl) (\(MkPairOk (MkQuadOk ow os1 _ ox1) _) MkQxWS1X1Rel -> MkTripleOk ow os1 ox1)
    qxWSS :: SetFun (TriPair (TriQuad w s s x) x) (TriTriple w s s) (PairOk (TriQuad w s s x) x (QuadOk w s s x okW okS okS okX) okX) (TripleOk w s s okW okS okS) (QxWSSRel w s x)
    qxWSS = MkSetFun (\(MkPairOk (MkQuadOk ow os1 os2 _) _) -> MkSomeRelOut (MkTripleOk ow os1 os2) MkQxWSSRel) (\_ MkQxWSSRel MkQxWSSRel -> Refl) (\(MkPairOk (MkQuadOk ow os1 os2 _) _) MkQxWSSRel -> MkTripleOk ow os1 os2)

-- | Auxiliary projection @(w, s1, s2, x) |-> (w, s2)@.
data Q13Rel' (w :: Type) (s :: Type) (x :: Type) (a :: TriQuad w s s x) (b :: TriPair w s) where
    MkQ13Rel' :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {vx :: x}. Q13Rel' w s x (MkTriQuad vw s1 s2 vx) (MkTriPair vw s2)

-- | Auxiliary projection @((w, s1, s2, x1), x2) |-> (w, s1, x1)@.
data QxWS1X1Rel (w :: Type) (s :: Type) (x :: Type) (a :: TriPair (TriQuad w s s x) x) (b :: TriTriple w s x) where
    MkQxWS1X1Rel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {x1 :: x} {x2 :: x}. QxWS1X1Rel w s x (MkTriPair (MkTriQuad vw s1 s2 x1) x2) (MkTriTriple vw s1 x1)

-- | Auxiliary projection @((w, s1, s2, x1), x2) |-> (w, s1, s2)@.
data QxWSSRel (w :: Type) (s :: Type) (x :: Type) (a :: TriPair (TriQuad w s s x) x) (b :: TriTriple w s s) where
    MkQxWSSRel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {s1 :: s} {s2 :: s} {x1 :: x} {x2 :: x}. QxWSSRel w s x (MkTriPair (MkTriQuad vw s1 s2 x1) x2) (MkTriTriple vw s1 s2)

-- | Auxiliary projection @(w, s, x1, x2) |-> (w, x1, x2)@ for 'triChiBeta'.
data Q134WXRel (w :: Type) (s :: Type) (x :: Type) (a :: TriQuad w s x x) (b :: TriTriple w x x) where
    MkQ134WXRel :: forall {w :: Type} {s :: Type} {x :: Type} {vw :: w} {vs :: s} {x1 :: x} {x2 :: x}. Q134WXRel w s x (MkTriQuad vw vs x1 x2) (MkTriTriple vw x1 x2)

-- | Pullback beta law for the characteristic square: @m . u <=> h@.
triChiBeta ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relH :: TPred prop (TriPair w x)}
        {relK :: TPred prop (TriPair w TriUnit)}
        {ch12 :: TPred prop (TriTriple w x prop)}
        {ch23 :: TPred prop (TriTriple w x prop)}
        {chm :: TPred prop (TriTriple w x prop)}
        {chiH :: TPred prop (TriPair w prop)}
        {tk12 :: TPred prop (TriTriple w TriUnit prop)}
        {tk23 :: TPred prop (TriTriple w TriUnit prop)}
        {tkm :: TPred prop (TriTriple w TriUnit prop)}
        {trueK :: TPred prop (TriPair w prop)}
        {h13 :: TPred prop (TriTriple w s x)}
        {m23 :: TPred prop (TriTriple w s x)}
        {hm :: TPred prop (TriTriple w s x)}
        {relU :: TPred prop (TriPair w s)}
        {mu12 :: TPred prop (TriTriple w s x)}
        {mu23 :: TPred prop (TriTriple w s x)}
        {mum :: TPred prop (TriTriple w s x)}
        {mU :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
    TriCompSpec prop meetR reidxR exR w x prop okW okX (AllOk prop) relH relChi ch12 ch23 chm chiH ->
    TriCompSpec prop meetR reidxR exR w TriUnit prop okW (AllOk TriUnit) (AllOk prop) relK relTrue tk12 tk23 tkm trueK ->
    TriMorEq prop ent w okW prop (AllOk prop) chiH trueK ->
    TriChiLiftSpec prop meetR reidxR exR w s x okW okS okX relH relM h13 m23 hm relU ->
    TriCompSpec prop meetR reidxR exR w s x okW okS okX relU relM mu12 mu23 mum mU ->
    TriMorEq prop ent w okW x okX mU relH
triChiBeta tp rRelTrue morM isMono chiSp morH spCH spTK eqSq liftSp@(MkTriChiLiftSpec rH13 rM23 mrHM eU) spMU@(MkTriCompSpec rMU12 rMU23 mrMU eMU) =
    let morU = triChiPullback tp rRelTrue morM isMono chiSp morH spCH spTK eqSq liftSp
        morMU = compTriMor tp morM morU spMU
        hpWSX = trFiber tp @(TriTriple w s x) @(TripleOk w s x okW okS okX)
        hpQ = trFiber tp @(TriQuad w s x x) @(QuadOk w s x x okW okS okX okX)
        p12WSX = proj12SetFun @w @s @x @okW @okS @okX
        p13WSX = proj13SetFun @w @s @x @okW @okS @okX
        p23WSX = proj23SetFun @w @s @x @okW @okS @okX
        q123 = q123SetFun @w @s @x @x @okW @okS @okX @okX
        q124 = q124SetFun @w @s @x @x @okW @okS @okX @okX
        q234 = q234SetFun @w @s @x @x @okW @okS @okX @okX
        q134WX :: SetFun (TriQuad w s x x) (TriTriple w x x) (QuadOk w s x x okW okS okX okX) (TripleOk w x x okW okX okX) (Q134WXRel w s x)
        q134WX = MkSetFun (\(MkQuadOk ow _ ox1 ox2) -> MkSomeRelOut (MkTripleOk ow ox1 ox2) MkQ134WXRel) (\_ MkQ134WXRel MkQ134WXRel -> Refl) (\(MkQuadOk ow _ ox1 ox2) MkQ134WXRel -> MkTripleOk ow ox1 ox2)
        p12SXX = proj12SetFun @s @x @x @okS @okX @okX
        p13SXX = proj13SetFun @s @x @x @okS @okX @okX
        p23SXX = proj23SetFun @s @x @x @okS @okX @okX
        p12WXX = proj12SetFun @w @x @x @okW @okX @okX
        p23WXX = proj23SetFun @w @x @x @okW @okX @okX
        p13WXX = proj13SetFun @w @x @x @okW @okX @okX
        pbB :: SetPullback (TriTriple w s x) (TriTriple w s x) (TriPair w s) (TriQuad w s x x) (TripleOk w s x okW okS okX) (TripleOk w s x okW okS okX) (PairOk w s okW okS) (QuadOk w s x x okW okS okX okX) (Proj12Rel w s x) (Proj12Rel w s x) (Q123Rel w s x x) (Q124Rel w s x x)
        pbB =
            MkSetPullback
                { spF = p12WSX
                , spG = p12WSX
                , spP1 = q123
                , spP2 = q124
                , spComm = \_ MkQ123Rel MkQ124Rel MkProj12Rel MkProj12Rel -> Refl
                , spFill = \(MkTripleOk ow os ox1) (MkTripleOk _ _ ox2) MkProj12Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ow os ox1 ox2) MkQ123Rel MkQ124Rel
                }
     in triMorEqFromLeft tp morMU morH $
            case (trReidxTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q123Rel w s x x) @hm q123, trReidxTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s x x) @mu23 q124, trReidxTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s x x) @h13 q124) of
                (MkSomeTriposPred @qHM rQHM, MkSomeTriposPred @qM2 rQM2, MkSomeTriposPred rQH2) ->
                    case (trExistsTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s x x) @qHM q124, hpMeet hpQ (allOk @qM2) (allOk @qHM)) of
                        (MkSomeTriposPred @exQHM eQHM, MkSomeMeet @mQ _ mrQ _) ->
                            case (hpMeet hpWSX (allOk @mu23) (allOk @exQHM), trExistsTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q124Rel w s x x) @mQ q124) of
                                (MkSomeMeet _ mrMEx _, MkSomeTriposPred eMQ) ->
                                    case (trReidxTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q123Rel w s x x) @h13 q123, trReidxTot tp @(TriQuad w s x x) @(TriTriple w s x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w s x okW okS okX) @(Q123Rel w s x x) @m23 q123, trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj12Rel s x x) @relM p12SXX, trReidxTot tp @(TriTriple s x x) @(TriPair s x) @(TripleOk s x x okS okX okX) @(PairOk s x okS okX) @(Proj13Rel s x x) @relM p13SXX, trReidxTot tp @(TriTriple s x x) @(TriPair x x) @(TripleOk s x x okS okX okX) @(PairOk x x okX okX) @(Proj23Rel s x x) @eqX p23SXX) of
                                        (MkSomeTriposPred @qh1 rQH1, MkSomeTriposPred @qm1 rQM1, MkSomeTriposPred @s1 rS1, MkSomeTriposPred @s2 rS2, MkSomeTriposPred @sE rSE) ->
                                            case (hpMeet hpQ (allOk @qh1) (allOk @qm1), hpMeet (trFiber tp @(TriTriple s x x) @(TripleOk s x x okS okX okX)) (allOk @s1) (allOk @s2), trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @relH p12WXX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23WXX, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj13Rel w x x) @relH p13WXX) of
                                                (MkSomeMeet _ mrQHM _, MkSomeMeet @mS _ mrS _, MkSomeTriposPred @w1 rW1, MkSomeTriposPred @wE rWE, MkSomeTriposPred @w2 rW2) ->
                                                    case hpMeet (trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)) (allOk @w1) (allOk @wE) of
                                                        MkSomeMeet @mW _ mrW _ ->
                                                            case (trReidxTot tp @(TriQuad w s x x) @(TriTriple s x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk s x x okS okX okX) @(Q234Rel w s x x) @s1 q234, trReidxTot tp @(TriQuad w s x x) @(TriTriple s x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk s x x okS okX okX) @(Q234Rel w s x x) @s2 q234, trReidxTot tp @(TriQuad w s x x) @(TriTriple s x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk s x x okS okX okX) @(Q234Rel w s x x) @sE q234, trReidxTot tp @(TriQuad w s x x) @(TriTriple s x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk s x x okS okX okX) @(Q234Rel w s x x) @mS q234) of
                                                                (MkSomeTriposPred @a1 ra1, MkSomeTriposPred @a2 ra2, MkSomeTriposPred rAE, MkSomeTriposPred rAM) ->
                                                                    case (hpMeet hpQ (allOk @a1) (allOk @a2), trReidxTot tp @(TriQuad w s x x) @(TriTriple w x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w x x okW okX okX) @(Q134WXRel w s x) @w1 q134WX, trReidxTot tp @(TriQuad w s x x) @(TriTriple w x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w x x okW okX okX) @(Q134WXRel w s x) @wE q134WX, trReidxTot tp @(TriQuad w s x x) @(TriTriple w x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w x x okW okX okX) @(Q134WXRel w s x) @w2 q134WX, trReidxTot tp @(TriQuad w s x x) @(TriTriple w x x) @(QuadOk w s x x okW okS okX okX) @(TripleOk w x x okW okX okX) @(Q134WXRel w s x) @mW q134WX) of
                                                                        (MkSomeMeet _ mrA _, MkSomeTriposPred @b1 rb1, MkSomeTriposPred @b2 rb2, MkSomeTriposPred rB2, MkSomeTriposPred rBM) ->
                                                                            case hpMeet hpQ (allOk @b1) (allOk @b2) of
                                                                                MkSomeMeet _ mrB _ ->
                                                                                    let toEx = hpTrans hpWSX (triMeetL tp mrMU) (preBwd (trBCExists tp pbB rQHM eQHM eU rMU12))
                                                                                        toFrob = hpTrans hpWSX (triMeetIntro tp mrMEx (triMeetR tp mrMU) toEx) (preBwd (triposFrobenius tp q124 rQM2 (hpMeetSpec hpQ mrQ) eMQ eQHM (hpMeetSpec hpWSX mrMEx)))
                                                                                        split1 = hpTrans hpQ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q123 mrHM rQH1 rQM1 rQHM mrQHM))
                                                                                        toA1 = hpTrans hpQ split1 (hpTrans hpQ (triMeetR tp mrQHM) (preFwd (triReidxSquare tp q123 p23WSX q234 p12SXX (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel)) rM23 rQM1 rS1 ra1)))
                                                                                        toA2 = hpTrans hpQ (triMeetL tp mrQ) (preFwd (triReidxSquare tp q124 p23WSX q234 p13SXX (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj23Rel)) rMU23 rQM2 rS2 ra2))
                                                                                        toAE = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrA toA1 toA2) (preBwd (triReidxMeetEq tp q234 mrS ra1 ra2 rAM mrA))) (trReidxMono tp q234 rAM rAE (tmSingleVal morM rS1 rS2 rSE mrS))
                                                                                        toB1 = hpTrans hpQ split1 (hpTrans hpQ (triMeetL tp mrQHM) (preFwd (triReidxSquare tp q123 p13WSX q134WX p12WXX (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134WXRel MkProj12Rel) (\_ (MkTriCompRel MkQ134WXRel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel)) rH13 rQH1 rW1 rb1)))
                                                                                        toB2 = hpTrans hpQ toAE (preFwd (triReidxSquare tp q234 p23SXX q134WX p23WXX (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQ134WXRel MkProj23Rel) (\_ (MkTriCompRel MkQ134WXRel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel)) rSE rAE rWE rb2))
                                                                                        stepQ = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrB toB1 toB2) (preBwd (triReidxMeetEq tp q134WX mrW rb1 rb2 rBM mrB))) (hpTrans hpQ (trReidxMono tp q134WX rBM rB2 (tmExtR morH rW1 rWE rW2 mrW)) (preFwd (triReidxSquare tp q134WX p13WXX q124 p13WSX (MkSetFunExtEq (\_ (MkTriCompRel MkQ134WXRel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134WXRel MkProj13Rel)) rW2 rB2 rH13 rQH2)))
                                                                                     in trExistsAdjBwd tp p13WSX eMU rH13 (hpTrans hpWSX toFrob (trExistsAdjBwd tp q124 eMQ rQH2 stepQ))

-- | Pullback uniqueness of the mediator @u : W -> S@ for @chi_m@.
triChiLiftUnique ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relH :: TPred prop (TriPair w x)}
        {relU1 :: TPred prop (TriPair w s)}
        {relU2 :: TPred prop (TriPair w s)}
        {mu1a :: TPred prop (TriTriple w s x)}
        {mu1b :: TPred prop (TriTriple w s x)}
        {mu1m :: TPred prop (TriTriple w s x)}
        {mU1 :: TPred prop (TriPair w x)}
        {mu2a :: TPred prop (TriTriple w s x)}
        {mu2b :: TPred prop (TriTriple w s x)}
        {mu2m :: TPred prop (TriTriple w s x)}
        {mU2 :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIsMono prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriMor prop ent meetR reidxR exR w okW eqW s okS eqS relU1 ->
    TriMor prop ent meetR reidxR exR w okW eqW s okS eqS relU2 ->
    TriCompSpec prop meetR reidxR exR w s x okW okS okX relU1 relM mu1a mu1b mu1m mU1 ->
    TriCompSpec prop meetR reidxR exR w s x okW okS okX relU2 relM mu2a mu2b mu2m mU2 ->
    TriMorEq prop ent w okW x okX mU1 relH ->
    TriMorEq prop ent w okW x okX mU2 relH ->
    TriMorEq prop ent w okW s okS relU1 relU2
triChiLiftUnique tp (MkTriIsMono isMono) morU1 morU2 sp1 sp2 eq1 eq2 =
    isMono morU1 morU2 sp1 sp2 (triMorEqTrans tp eq1 (triMorEqSym eq2))

-- | Uniqueness of the classifying morphism @chi_m : X -> Omega@ up to morphism equality.
triChiUnique ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {eqUnit :: TPred prop (TriPair TriUnit TriUnit)}
        {tr1 :: TPred prop (TriPair prop prop)}
        {tr2 :: TPred prop (TriPair prop prop)}
        {imp12 :: TPred prop (TriPair prop prop)}
        {imp21 :: TPred prop (TriPair prop prop)}
        {eqOm :: TPred prop (TriPair prop prop)}
        {relTrue :: TPred prop (TriPair TriUnit prop)}
        {s :: Type}
        {okS :: s -> Type}
        {eqS :: TPred prop (TriPair s s)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {relM :: TPred prop (TriPair s x)}
        {imgM :: TPred prop x}
        {eqXX :: TPred prop (TriPair x prop)}
        {img1 :: TPred prop (TriPair x prop)}
        {trC2 :: TPred prop (TriPair x prop)}
        {impC12 :: TPred prop (TriPair x prop)}
        {impC21 :: TPred prop (TriPair x prop)}
        {iffChi :: TPred prop (TriPair x prop)}
        {relChi :: TPred prop (TriPair x prop)}
        {relPhi :: TPred prop (TriPair x prop)}
        {bangS :: TPred prop (TriPair s TriUnit)}
        {pm12 :: TPred prop (TriTriple s x prop)}
        {pm23 :: TPred prop (TriTriple s x prop)}
        {pmm :: TPred prop (TriTriple s x prop)}
        {phiM :: TPred prop (TriPair s prop)}
        {tb12 :: TPred prop (TriTriple s TriUnit prop)}
        {tb23 :: TPred prop (TriTriple s TriUnit prop)}
        {tbm :: TPred prop (TriTriple s TriUnit prop)}
        {trueBang :: TPred prop (TriPair s prop)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eqUnit ->
    TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
    reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
    TriMor prop ent meetR reidxR exR s okS eqS x okX eqX relM ->
    TriChiSpec prop meetR impR reidxR exR tr s x okS okX eqX relM imgM eqXX img1 trC2 impC12 impC21 iffChi relChi ->
    TriMor prop ent meetR reidxR exR x okX eqX prop (AllOk prop) eqOm relPhi ->
    reidxR (TriPair s TriUnit) (TriPair s s) (PairOk s TriUnit okS (AllOk TriUnit)) (PairOk s s okS okS) (DiagFstRel s TriUnit) eqS bangS ->
    TriCompSpec prop meetR reidxR exR s x prop okS okX (AllOk prop) relM relPhi pm12 pm23 pmm phiM ->
    TriCompSpec prop meetR reidxR exR s TriUnit prop okS (AllOk TriUnit) (AllOk prop) bangS relTrue tb12 tb23 tbm trueBang ->
    TriMorEq prop ent s okS prop (AllOk prop) phiM trueBang ->
    ( forall
        (w :: Type)
        (okW :: w -> Type)
        (eqW :: TPred prop (TriPair w w))
        (relH :: TPred prop (TriPair w x))
        (relK :: TPred prop (TriPair w TriUnit))
        (ph12 :: TPred prop (TriTriple w x prop))
        (ph23 :: TPred prop (TriTriple w x prop))
        (phm :: TPred prop (TriTriple w x prop))
        (phiH :: TPred prop (TriPair w prop))
        (tk12 :: TPred prop (TriTriple w TriUnit prop))
        (tk23 :: TPred prop (TriTriple w TriUnit prop))
        (tkm :: TPred prop (TriTriple w TriUnit prop))
        (trueK :: TPred prop (TriPair w prop))
        (ans :: Type).
      TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relH ->
      TriMor prop ent meetR reidxR exR w okW eqW TriUnit (AllOk TriUnit) eqUnit relK ->
      TriCompSpec prop meetR reidxR exR w x prop okW okX (AllOk prop) relH relPhi ph12 ph23 phm phiH ->
      TriCompSpec prop meetR reidxR exR w TriUnit prop okW (AllOk TriUnit) (AllOk prop) relK relTrue tk12 tk23 tkm trueK ->
      TriMorEq prop ent w okW prop (AllOk prop) phiH trueK ->
      ( forall
            (relU :: TPred prop (TriPair w s))
            (mu12 :: TPred prop (TriTriple w s x))
            (mu23 :: TPred prop (TriTriple w s x))
            (mum :: TPred prop (TriTriple w s x))
            (mU :: TPred prop (TriPair w x)).
        TriMor prop ent meetR reidxR exR w okW eqW s okS eqS relU ->
        TriCompSpec prop meetR reidxR exR w s x okW okS okX relU relM mu12 mu23 mum mU ->
        TriMorEq prop ent w okW x okX mU relH ->
        ans
      ) ->
      ans
    ) ->
    TriMorEq prop ent x okX prop (AllOk prop) relPhi relChi
triChiUnique tp isTopUnit omSp rRelTrue morM chiSp@(MkTriChiSpec eImg rEqXX rImg1 rTrC2 iffChi mrChi) morPhi _ (MkTriCompSpec rPM12 rPM23 mrPM ePM) (MkTriCompSpec _ rTB23 mrTB eTB) eqPhiSq pbFactor =
    let objX = tmCod morM
        morChi = triChiMor tp omSp morM chiSp
        morTrue = triTrueMor tp isTopUnit omSp rRelTrue
        hpXP = trFiber tp @(TriPair x prop) @(PairOk x prop okX (AllOk prop))
        hpSXP = trFiber tp @(TriTriple s x prop) @(TripleOk s x prop okS okX (AllOk prop))
        hpSUP = trFiber tp @(TriTriple s TriUnit prop) @(TripleOk s TriUnit prop okS (AllOk TriUnit) (AllOk prop))
        hpSP = trFiber tp @(TriPair s prop) @(PairOk s prop okS (AllOk prop))
        hpX = trFiber tp @x @okX
        hpXSX = trFiber tp @(TriTriple x s x) @(TripleOk x s x okX okS okX)
        fstXP = fstSetFun @x @prop @okX @(AllOk prop)
        sndXP = sndSetFun @x @prop @okX @(AllOk prop)
        dfXP = diagFstSetFun @x @prop @okX @(AllOk prop)
        sndSX = sndSetFun @s @x @okS @okX
        sndSP = sndSetFun @s @prop @okS @(AllOk prop)
        sndUP = sndSetFun @TriUnit @prop @(AllOk TriUnit) @(AllOk prop)
        p12SXP = proj12SetFun @s @x @prop @okS @okX @(AllOk prop)
        p23SXP = proj23SetFun @s @x @prop @okS @okX @(AllOk prop)
        p13SXP = proj13SetFun @s @x @prop @okS @okX @(AllOk prop)
        p23SUP = proj23SetFun @s @TriUnit @prop @okS @(AllOk TriUnit) @(AllOk prop)
        p13SUP = proj13SetFun @s @TriUnit @prop @okS @(AllOk TriUnit) @(AllOk prop)
     in -- Build test subobject T = Eq(phi, true . !_X)
        triMorEqFromLeft tp morPhi morChi $
            case (hpMeet hpXP (allOk @relPhi) (allOk @img1), hpMeet hpXP (allOk @relPhi) (allOk @trC2)) of
                (MkSomeMeet _ mrPhiIm _, MkSomeMeet _ mrPhiTr _) ->
                    -- Direction 1: phi(x, p) /\ imgM(x) |- tr(p)
                    let pbDir1 :: SetPullback (TriPair s x) (TriPair x prop) x (TriTriple s x prop) (PairOk s x okS okX) (PairOk x prop okX (AllOk prop)) okX (TripleOk s x prop okS okX (AllOk prop)) (SndRel s x) (FstRel x prop) (Proj12Rel s x prop) (Proj23Rel s x prop)
                        pbDir1 =
                            MkSetPullback
                                { spF = sndSX
                                , spG = fstXP
                                , spP1 = p12SXP
                                , spP2 = p23SXP
                                , spComm = \_ MkProj12Rel MkProj23Rel MkSndRel MkFstRel -> Refl
                                , spFill = \(MkPairOk os ox) (MkPairOk _ op) MkSndRel MkFstRel -> MkSomePbWitness (MkTripleOk os ox op) MkProj12Rel MkProj23Rel
                                }
                        dir1 =
                            case (trExistsTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @pm12 p23SXP, hpMeet hpSXP (allOk @pm23) (allOk @pm12), trReidxTot tp @(TriPair s prop) @prop @(PairOk s prop okS (AllOk prop)) @(AllOk prop) @(SndRel s prop) @tr sndSP, trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @phiM p13SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @trueBang p13SXP, trReidxTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @trC2 p23SXP) of
                                (MkSomeTriposPred @exPM12 ePM12, MkSomeMeet @mSwap _ mrSwap _, MkSomeTriposPred @trSP rTrSP, MkSomeTriposPred rP13PM, MkSomeTriposPred rP13TB, MkSomeTriposPred rP23Tr) ->
                                    case (hpMeet hpXP (allOk @relPhi) (allOk @exPM12), trExistsTot tp @(TriTriple s x prop) @(TriPair x prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk x prop okX (AllOk prop)) @(Proj23Rel s x prop) @mSwap p23SXP, trReidxTot tp @(TriTriple s TriUnit prop) @(TriPair s prop) @(TripleOk s TriUnit prop okS (AllOk TriUnit) (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s TriUnit prop) @trSP p13SUP, trReidxTot tp @(TriTriple s x prop) @(TriPair s prop) @(TripleOk s x prop okS okX (AllOk prop)) @(PairOk s prop okS (AllOk prop)) @(Proj13Rel s x prop) @trSP p13SXP) of
                                        (MkSomeMeet _ mrPhiEx _, MkSomeTriposPred eMSwap, MkSomeTriposPred rP13SUPTr, MkSomeTriposPred rP13SXPTr) ->
                                            let tbToTr = trExistsAdjBwd tp p13SUP eTB rP13SUPTr (hpTrans hpSUP (triMeetR tp mrTB) (preFwd (triReidxSquare tp p23SUP sndUP p13SUP sndSP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rRelTrue rTB23 rTrSP rP13SUPTr)))
                                                toEx = hpTrans hpXP (triMeetR tp mrPhiIm) (preBwd (trBCExists tp pbDir1 rPM12 ePM12 eImg rImg1))
                                                toFrob = hpTrans hpXP (triMeetIntro tp mrPhiEx (triMeetL tp mrPhiIm) toEx) (preBwd (triposFrobenius tp p23SXP rPM23 (hpMeetSpec hpSXP mrSwap) eMSwap ePM12 (hpMeetSpec hpXP mrPhiEx)))
                                                step = hpTrans hpSXP (triMeetIntro tp mrPM (triMeetR tp mrSwap) (triMeetL tp mrSwap)) (hpTrans hpSXP (trExistsAdjFwd tp p13SXP ePM rP13PM (hpRefl hpSP (allOk @phiM))) (hpTrans hpSXP (trReidxMono tp p13SXP rP13PM rP13TB (preFwd eqPhiSq)) (hpTrans hpSXP (trReidxMono tp p13SXP rP13TB rP13SXPTr tbToTr) (preFwd (triReidxSquare tp p13SXP sndSP p23SXP sndXP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rTrSP rP13SXPTr rTrC2 rP23Tr)))))
                                             in hpTrans hpXP toFrob (trExistsAdjBwd tp p23SXP eMSwap rP23Tr step)
                        -- Direction 2: phi(x, p) /\ tr(p) |- imgM(x), via test subobject T = Eq(phi, true . !_X)!
                        dir2 =
                            case triBangTot tp @x @okX @eqX of
                                MkSomeTriposPred @bangX rBangX ->
                                    let morBangX = triBangMor tp objX isTopUnit rBangX
                                     in case triCompTot tp @x @TriUnit @prop @okX @(AllOk TriUnit) @(AllOk prop) @bangX @relTrue of
                                            MkSome4 spTX@(MkTriCompSpec rTX12 rTX23 mrTX eTX) ->
                                                let morTX = compTriMor tp morTrue morBangX spTX
                                                 in case triEqObjTot tp @x @prop @okX @(AllOk prop) @eqX @relPhi @_ of
                                                        MkSome4 eqSp@(MkTriEqObjSpec mrFG eEq rEqDom mrEqT) ->
                                                            let objT = triEqObj tp morPhi morTX eqSp
                                                                morIncl = triEqInclMor tp morPhi morTX eqSp
                                                             in case (triBangTot tp @x @okX @_, triCompTot tp @x @x @prop @okX @okX @(AllOk prop) @_ @relPhi, triCompTot tp @x @x @prop @okX @okX @(AllOk prop) @_ @_, triCompTot tp @x @x @TriUnit @okX @okX @(AllOk TriUnit) @_ @bangX) of
                                                                    (MkSomeTriposPred rBangT, MkSome4 spPhiI, MkSome4 spTXI, MkSome4 spBXInc) ->
                                                                        let morBangT = triBangMor tp objT isTopUnit rBangT
                                                                         in case triCompTot tp @x @TriUnit @prop @okX @(AllOk TriUnit) @(AllOk prop) @_ @relTrue of
                                                                                MkSome4 spTrueBT ->
                                                                                    case triCompTot tp @x @TriUnit @prop @okX @(AllOk TriUnit) @(AllOk prop) @_ @relTrue of
                                                                                        MkSome4 spTrueBXInc ->
                                                                                            let eqFork = triEqForks tp morPhi morTX eqSp spPhiI spTXI
                                                                                                eqAss = triAssoc tp morIncl morBangX morTrue spBXInc spTX spTXI spTrueBXInc
                                                                                                eqB = triBangUnique tp isTopUnit rBangT (compTriMor tp morBangX morIncl spBXInc)
                                                                                                eqCong = triCompCong tp spTrueBXInc spTrueBT eqB (triMorEqRefl tp)
                                                                                                eqSqT = triMorEqTrans tp eqFork (triMorEqTrans tp eqAss eqCong)
                                                                                             in pbFactor morIncl morBangT spPhiI spTrueBT eqSqT $ \morU (MkTriCompSpec _ rMU23 mrMU eMU) eqMUIncl ->
                                                                                                    -- Now eqT(x, x) = incl(x, x) |- (m . u)(x, x) |- imgM(x)!
                                                                                                    let secU = unitMidSecSetFun @x @prop @okX @(AllOk prop)
                                                                                                        p12XUP = proj12SetFun @x @TriUnit @prop @okX @(AllOk TriUnit) @(AllOk prop)
                                                                                                        p23XUP = proj23SetFun @x @TriUnit @prop @okX @(AllOk TriUnit) @(AllOk prop)
                                                                                                        p13XUP = proj13SetFun @x @TriUnit @prop @okX @(AllOk TriUnit) @(AllOk prop)
                                                                                                        dfXU = diagFstSetFun @x @TriUnit @okX @(AllOk TriUnit)
                                                                                                        unitFst :: SetFun (TriPair x prop) (TriPair x TriUnit) (PairOk x prop okX (AllOk prop)) (PairOk x TriUnit okX (AllOk TriUnit)) (UnitFstRel x prop)
                                                                                                        unitFst = MkSetFun (\(MkPairOk ox _) -> MkSomeRelOut (MkPairOk ox MkAllOk) MkUnitFstRel) (\_ MkUnitFstRel MkUnitFstRel -> Refl) (\(MkPairOk ox _) MkUnitFstRel -> MkPairOk ox MkAllOk)
                                                                                                        unitSnd :: SetFun (TriPair x prop) (TriPair TriUnit prop) (PairOk x prop okX (AllOk prop)) (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (UnitSndRel x prop)
                                                                                                        unitSnd = MkSetFun (\(MkPairOk _ op) -> MkSomeRelOut (MkPairOk MkAllOk op) MkUnitSndRel) (\_ MkUnitSndRel MkUnitSndRel -> Refl) (\(MkPairOk _ op) MkUnitSndRel -> MkPairOk MkAllOk op)
                                                                                                        p23XSX = proj23SetFun @x @s @x @okX @okS @okX
                                                                                                        p13XSX = proj13SetFun @x @s @x @okX @okS @okX
                                                                                                     in case (trReidxTot tp @(TriPair x prop) @(TriTriple x TriUnit prop) @(PairOk x prop okX (AllOk prop)) @(TripleOk x TriUnit prop okX (AllOk TriUnit) (AllOk prop)) @(UnitMidSecRel x prop) @_ secU, trReidxTot tp @(TriPair x prop) @(TriTriple x TriUnit prop) @(PairOk x prop okX (AllOk prop)) @(TripleOk x TriUnit prop okX (AllOk TriUnit) (AllOk prop)) @(UnitMidSecRel x prop) @_ secU, trReidxTot tp @(TriPair x prop) @(TriTriple x TriUnit prop) @(PairOk x prop okX (AllOk prop)) @(TripleOk x TriUnit prop okX (AllOk TriUnit) (AllOk prop)) @(UnitMidSecRel x prop) @_ secU, trReidxTot tp @(TriPair x prop) @(TriPair x TriUnit) @(PairOk x prop okX (AllOk prop)) @(PairOk x TriUnit okX (AllOk TriUnit)) @(UnitFstRel x prop) @bangX unitFst, trReidxTot tp @(TriPair x prop) @(TriPair TriUnit prop) @(PairOk x prop okX (AllOk prop)) @(PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) @(UnitSndRel x prop) @relTrue unitSnd) of
                                                                                                            (MkSomeTriposPred @u12 rU12, MkSomeTriposPred @u23 rU23, MkSomeTriposPred rUM, MkSomeTriposPred rUF, MkSomeTriposPred rUS) ->
                                                                                                                case (hpMeet hpXP (allOk @u12) (allOk @u23), trReidxTot tp @(TriPair x prop) @x @(PairOk x prop okX (AllOk prop)) @okX @(FstRel x prop) @_ fstXP, trReidxTot tp @(TriPair x prop) @(TriPair x x) @(PairOk x prop okX (AllOk prop)) @(PairOk x x okX okX) @(DiagFstRel x prop) @_ dfXP, trReidxTot tp @(TriPair x prop) @(TriPair x x) @(PairOk x prop okX (AllOk prop)) @(PairOk x x okX okX) @(DiagFstRel x prop) @_ dfXP, trReidxTot tp @(TriPair x x) @x @(PairOk x x okX okX) @okX @(SndRel x x) @imgM (sndSetFun @x @x @okX @okX)) of
                                                                                                                    (MkSomeMeet _ mrU _, MkSomeTriposPred rFstExEq, MkSomeTriposPred rDfT, MkSomeTriposPred rDfMU, MkSomeTriposPred @sndImgXX rSndImgXX) ->
                                                                                                                        case (trReidxTot tp @(TriTriple x s x) @(TriPair x x) @(TripleOk x s x okX okS okX) @(PairOk x x okX okX) @(Proj13Rel x s x) @sndImgXX p13XSX, trReidxTot tp @(TriPair s x) @x @(PairOk s x okS okX) @okX @(SndRel s x) @imgM sndSX) of
                                                                                                                            (MkSomeTriposPred rP13Img, MkSomeTriposPred @sImgSX rSImgSX) ->
                                                                                                                                case (trReidxTot tp @(TriTriple x s x) @(TriPair s x) @(TripleOk x s x okX okS okX) @(PairOk s x okS okX) @(Proj23Rel x s x) @sImgSX p23XSX, trReidxTot tp @(TriPair x prop) @(TriPair x x) @(PairOk x prop okX (AllOk prop)) @(PairOk x x okX okX) @(DiagFstRel x prop) @_ dfXP, trReidxTot tp @(TriPair x prop) @(TriPair x x) @(PairOk x prop okX (AllOk prop)) @(PairOk x x okX okX) @(DiagFstRel x prop) @sndImgXX dfXP) of
                                                                                                                                    (MkSomeTriposPred rP23SImg, MkSomeTriposPred @dfDom rDfDom, MkSomeTriposPred rDfImg) ->
                                                                                                                                        case (hpMeet hpXP (allOk @eqXX) (allOk @dfDom), morU) of
                                                                                                                                            (MkSomeMeet _ mrDfT _, _) ->
                                                                                                                                                let toU12 = hpTrans hpXP (triMeetL tp mrPhiTr) (hpTrans hpXP (tmStrictL morPhi rEqXX) (hpTrans hpXP (preFwd (triReidxCompExt tp unitFst dfXU dfXP (MkSetFunExtEq (\(MkPairOk _ _) MkDiagFstRel -> MkTriCompRel MkUnitFstRel MkDiagFstRel) (\_ (MkTriCompRel MkUnitFstRel MkDiagFstRel) -> MkDiagFstRel)) rBangX rUF rEqXX)) (preFwd (triReidxCompExt tp secU p12XUP unitFst (MkSetFunExtEq (\(MkPairOk _ _) MkUnitFstRel -> MkTriCompRel MkUnitMidSecRel MkProj12Rel) (\_ (MkTriCompRel MkUnitMidSecRel MkProj12Rel) -> MkUnitFstRel)) rTX12 rU12 rUF))))
                                                                                                                                                    toU23 = hpTrans hpXP (triMeetR tp mrPhiTr) (hpTrans hpXP (preFwd (triReidxCompExt tp unitSnd sndUP sndXP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkUnitSndRel MkSndRel) (\_ (MkTriCompRel MkUnitSndRel MkSndRel) -> MkSndRel)) rRelTrue rUS rTrC2)) (preFwd (triReidxCompExt tp secU p23XUP unitSnd (MkSetFunExtEq (\(MkPairOk _ _) MkUnitSndRel -> MkTriCompRel MkUnitMidSecRel MkProj23Rel) (\_ (MkTriCompRel MkUnitMidSecRel MkProj23Rel) -> MkUnitSndRel)) rTX23 rU23 rUS)))
                                                                                                                                                    toTX = hpTrans hpXP (hpTrans hpXP (triMeetIntro tp mrU toU12 toU23) (preBwd (triReidxMeetEq tp secU mrTX rU12 rU23 rUM mrU))) (triGraphExists tp secU p13XUP (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkUnitMidSecRel MkProj13Rel) (\_ (MkTriCompRel MkUnitMidSecRel MkProj13Rel) -> MkIdRel)) rUM eTX)
                                                                                                                                                    toFG = triMeetIntro tp mrFG (triMeetL tp mrPhiTr) toTX
                                                                                                                                                    toExEq = hpTrans hpXP toFG (trExistsAdjFwd tp fstXP eEq rFstExEq (hpRefl hpX (allOk @_)))
                                                                                                                                                    toDfDom = hpTrans hpXP toExEq (preFwd (triReidxCompExt tp dfXP (fstSetFun @x @x @okX @okX) fstXP (MkSetFunExtEq (\(MkPairOk _ _) MkFstRel -> MkTriCompRel MkDiagFstRel MkFstRel) (\_ (MkTriCompRel MkDiagFstRel MkFstRel) -> MkFstRel)) rEqDom rDfDom rFstExEq))
                                                                                                                                                    toDfT = hpTrans hpXP (triMeetIntro tp mrDfT (hpTrans hpXP (triMeetL tp mrPhiTr) (tmStrictL morPhi rEqXX)) toDfDom) (preBwd (triReidxMeetEq tp dfXP mrEqT rEqXX rDfDom rDfT mrDfT))
                                                                                                                                                    muToImg = trExistsAdjBwd tp p13XSX eMU rP13Img (hpTrans hpXSX (triMeetR tp mrMU) (hpTrans hpXSX (trReidxMono tp p23XSX rMU23 rP23SImg (trExistsAdjFwd tp sndSX eImg rSImgSX (hpRefl hpX (allOk @imgM)))) (preFwd (triReidxSquare tp p23XSX sndSX p13XSX (sndSetFun @x @x @okX @okX) (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rSImgSX rP23SImg rSndImgXX rP13Img))))
                                                                                                                                                    toDfMU = hpTrans hpXP toDfT (trReidxMono tp dfXP rDfT rDfMU (preBwd eqMUIncl))
                                                                                                                                                 in hpTrans hpXP toDfMU (hpTrans hpXP (trReidxMono tp dfXP rDfMU rDfImg muToImg) (preBwd (triReidxCompExt tp dfXP (sndSetFun @x @x @okX @okX) fstXP (MkSetFunExtEq (\(MkPairOk _ _) MkFstRel -> MkTriCompRel MkDiagFstRel MkSndRel) (\_ (MkTriCompRel MkDiagFstRel MkSndRel) -> MkFstRel)) rSndImgXX rDfImg rImg1)))
                     in hpTrans hpXP (triMeetIntro tp mrChi (tmStrictL morPhi rEqXX) (triIffIntro tp iffChi mrPhiIm dir1 mrPhiTr dir2)) (hpRefl hpXP (allOk @relChi))

-- ---------------------------------------------------------------------------
-- 3. Power-set currying and power objects P(X)
-- ---------------------------------------------------------------------------

-- | Product of two Set relations @(f x g) (u, v) (u', v')@.
data PairMapRel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (f :: a -> c -> Type) (g :: b -> d -> Type) (p :: TriPair a b) (q :: TriPair c d) where
    MkPairMapRel ::
        forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {f :: a -> c -> Type} {g :: b -> d -> Type} {u :: a} {v :: b} {u' :: c} {v' :: d}.
        f u u' ->
        g v v' ->
        PairMapRel a b c d f g (MkTriPair u v) (MkTriPair u' v')

-- | Product 'SetFun' @f x g : (a x b) -> (c x d)@.
pairMapSetFun ::
    forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {okA :: a -> Type} {okB :: b -> Type} {okC :: c -> Type} {okD :: d -> Type} {f :: a -> c -> Type} {g :: b -> d -> Type}.
    SetFun a c okA okC f ->
    SetFun b d okB okD g ->
    SetFun (TriPair a b) (TriPair c d) (PairOk a b okA okB) (PairOk c d okC okD) (PairMapRel a b c d f g)
pairMapSetFun sfF sfG =
    MkSetFun
        ( \(MkPairOk oa ob) ->
            case (sfTotal sfF oa, sfTotal sfG ob) of
                (MkSomeRelOut oc rF, MkSomeRelOut od rG) ->
                    MkSomeRelOut (MkPairOk oc od) (MkPairMapRel rF rG)
        )
        ( \(MkPairOk oa ob) (MkPairMapRel rf1 rg1) (MkPairMapRel rf2 rg2) ->
            case (sfFun sfF oa rf1 rf2, sfFun sfG ob rg1 rg2) of
                (Refl, Refl) -> Refl
        )
        ( \(MkPairOk oa ob) (MkPairMapRel rf rg) ->
            MkPairOk (sfCodOk sfF oa rf) (sfCodOk sfG ob rg)
        )

{- | Power-set currying witness for a 'Tripos'.
See Note [Power-set currying via HasPowerCarrier].
-}
type HasPowerCarrier ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    (forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type) ->
    Type
data HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR where
    MkHasPowerCarrier ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop)
            (curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type).
        { pcCurryFun ::
            forall (x :: Type) (z :: Type) (okZ :: z -> Type) (r :: TPred prop (TriPair x z)).
            SetFun z (TPred prop x) okZ (AllOk (TPred prop x)) (curryR x z r)
        , pcBeta ::
            forall
                (x :: Type)
                (z :: Type)
                (okX :: x -> Type)
                (okZ :: z -> Type)
                (r :: TPred prop (TriPair x z))
                (evTr :: TPred prop (TriPair x (TPred prop x)))
                (lhs :: TPred prop (TriPair x z)).
            reidxR (TriPair x (TPred prop x)) prop (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (AllOk prop) (EvalPredRel prop x) tr evTr ->
            reidxR (TriPair x z) (TriPair x (TPred prop x)) (PairOk x z okX okZ) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairMapRel x z x (TPred prop x) (IdRel x) (curryR x z r)) evTr lhs ->
            PreEquiv (ent (TriPair x z) (PairOk x z okX okZ)) lhs r
        } ->
        HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR

-- | Zero-existential slice GADT making partial application matchable for localic triposes.
data LocSlice (w :: Type) (x :: Type) (z :: Type) (r :: TPred (LocProp w) (TriPair x z)) (vz :: z) (vx :: x) (vw :: w) where
    MkLocSlice ::
        forall (w :: Type) (x :: Type) (z :: Type) (r :: TPred (LocProp w) (TriPair x z)) {vz :: z} {vx :: x} {vw :: w}.
        r (MkTriPair vx vz) vw ->
        LocSlice w x z r vz vx vw

-- | Relational currying graph for localic triposes.
data LocCurryRel (w :: Type) (x :: Type) (z :: Type) (r :: TPred (LocProp w) (TriPair x z)) (vz :: z) (phi :: TPred (LocProp w) x) where
    MkLocCurryRel ::
        forall (w :: Type) (x :: Type) (z :: Type) (r :: TPred (LocProp w) (TriPair x z)) {vz :: z}.
        LocCurryRel w x z r vz (LocSlice w x z r vz)

-- | Every localic tripos over any preorder @(w, leW)@ has a 'HasPowerCarrier' instance.
localicPowerCarrier ::
    forall (w :: Type) (leW :: w -> w -> Type).
    IsPreorder w leW ->
    HasPowerCarrier
        (LocProp w)
        (LocEnt w leW)
        (LocMeetGraph w leW)
        (LocImpGraph w leW)
        (LocReidxGraph w leW)
        (LocExistsGraph w leW)
        (LocForallGraph w leW)
        (LocTr w)
        (LocCurryRel w)
localicPowerCarrier po =
    MkHasPowerCarrier
        { pcCurryFun =
            MkSetFun
                (\_ -> MkSomeRelOut MkAllOk MkLocCurryRel)
                (\_ MkLocCurryRel MkLocCurryRel -> Refl)
                (\_ MkLocCurryRel -> MkAllOk)
        , pcBeta = \MkLocReidxGraph MkLocReidxGraph ->
            MkPreEquiv
                ( MkLocEnt $ \(MkPairOk _ _) (MkSatDown le1 (MkLocReidx (MkPairMapRel MkIdRel MkLocCurryRel) (MkSatDown le2 (MkLocReidx MkEvalPredRel (MkSatDown le3 (MkLocTr (MkLocSlice h))))))) ->
                    MkSatDown (poTrans po le1 (poTrans po le2 le3)) h
                )
                ( MkLocEnt $ \(MkPairOk _ _) (MkSatDown le1 h) ->
                    satDownIntro po (MkLocReidx (MkPairMapRel MkIdRel MkLocCurryRel) (satDownIntro po (MkLocReidx MkEvalPredRel (MkSatDown le1 (MkLocTr (MkLocSlice h))))))
                )
        }

-- | Projection @(a, b, c) |-> c@ from a triple.
data Proj3Rel (a :: Type) (b :: Type) (c :: Type) (t :: TriTriple a b c) (z :: c) where
    MkProj3Rel :: forall {a :: Type} {b :: Type} {c :: Type} {u :: a} {v :: b} {w :: c}. Proj3Rel a b c (MkTriTriple u v w) w

-- | Set-function for 'Proj3Rel'.
proj3SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type).
    SetFun (TriTriple a b c) c (TripleOk a b c okA okB okC) okC (Proj3Rel a b c)
proj3SetFun =
    MkSetFun
        (\(MkTripleOk _ _ oc) -> MkSomeRelOut oc MkProj3Rel)
        (\_ MkProj3Rel MkProj3Rel -> Refl)
        (\(MkTripleOk _ _ oc) MkProj3Rel -> oc)

-- | Specification of strictness @strictP(phi) := forall x. phi(x) => eqX(x, x)@ on @P(X)@.
type TriPowStrictSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TPred prop x) ->
    Type
data TriPowStrictSpec prop impR reidxR allR x okX eqX evTr eqXX strictImp strictP where
    MkTriPowStrictSpec ::
        forall
            (prop :: Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (evTr :: TPred prop (TriPair x (TPred prop x)))
            (eqXX :: TPred prop (TriPair x (TPred prop x)))
            (strictImp :: TPred prop (TriPair x (TPred prop x)))
            (strictP :: TPred prop (TPred prop x)).
        reidxR (TriPair x (TPred prop x)) (TriPair x x) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x x okX okX) (DiagFstRel x (TPred prop x)) eqX eqXX ->
        impR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) evTr eqXX strictImp ->
        allR (TriPair x (TPred prop x)) (TPred prop x) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (AllOk (TPred prop x)) (SndRel x (TPred prop x)) strictImp strictP ->
        TriPowStrictSpec prop impR reidxR allR x okX eqX evTr eqXX strictImp strictP

-- | Specification of extensionality @extP(phi) := forall x1 x2. eqX(x1, x2) /\ phi(x1) => phi(x2)@ on @P(X)@.
type TriPowExtSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TPred prop x) ->
    Type
data TriPowExtSpec prop meetR impR reidxR allR x okX eqX evTr eq12 ev13 ev23 mEqEv extImp extP where
    MkTriPowExtSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (evTr :: TPred prop (TriPair x (TPred prop x)))
            (eq12 :: TPred prop (TriTriple x x (TPred prop x)))
            (ev13 :: TPred prop (TriTriple x x (TPred prop x)))
            (ev23 :: TPred prop (TriTriple x x (TPred prop x)))
            (mEqEv :: TPred prop (TriTriple x x (TPred prop x)))
            (extImp :: TPred prop (TriTriple x x (TPred prop x)))
            (extP :: TPred prop (TPred prop x)).
        reidxR (TriTriple x x (TPred prop x)) (TriPair x x) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) (PairOk x x okX okX) (Proj12Rel x x (TPred prop x)) eqX eq12 ->
        reidxR (TriTriple x x (TPred prop x)) (TriPair x (TPred prop x)) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (Proj13Rel x x (TPred prop x)) evTr ev13 ->
        reidxR (TriTriple x x (TPred prop x)) (TriPair x (TPred prop x)) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (Proj23Rel x x (TPred prop x)) evTr ev23 ->
        meetR (TriTriple x x (TPred prop x)) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) eq12 ev13 mEqEv ->
        impR (TriTriple x x (TPred prop x)) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) mEqEv ev23 extImp ->
        allR (TriTriple x x (TPred prop x)) (TPred prop x) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) (AllOk (TPred prop x)) (Proj3Rel x x (TPred prop x)) extImp extP ->
        TriPowExtSpec prop meetR impR reidxR allR x okX eqX evTr eq12 ev13 ev23 mEqEv extImp extP

{- | Full zero-existential specification of the power object PER
@eqPow(p1, p2) := (domP(p1) /\ domP(p2)) /\ (forall x. p1(x) <=> p2(x))@.
-}
type TriPowEqSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    forall (x :: Type) ->
    (x -> Type) ->
    TPred prop (TriPair x x) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TPred prop x) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TriTriple x x (TPred prop x)) ->
    TPred prop (TPred prop x) ->
    TPred prop (TPred prop x) ->
    TPred prop (TriTriple x (TPred prop x) (TPred prop x)) ->
    TPred prop (TriTriple x (TPred prop x) (TPred prop x)) ->
    TPred prop (TriTriple x (TPred prop x) (TPred prop x)) ->
    TPred prop (TriTriple x (TPred prop x) (TPred prop x)) ->
    TPred prop (TriTriple x (TPred prop x) (TPred prop x)) ->
    TPred prop (TriPair (TPred prop x) (TPred prop x)) ->
    TPred prop (TriPair (TPred prop x) (TPred prop x)) ->
    TPred prop (TriPair (TPred prop x) (TPred prop x)) ->
    TPred prop (TriPair (TPred prop x) (TPred prop x)) ->
    TPred prop (TriPair (TPred prop x) (TPred prop x)) ->
    Type
data TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow where
    MkTriPowEqSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop)
            (x :: Type)
            (okX :: x -> Type)
            (eqX :: TPred prop (TriPair x x))
            (evTr :: TPred prop (TriPair x (TPred prop x)))
            (eqXX :: TPred prop (TriPair x (TPred prop x)))
            (strictImp :: TPred prop (TriPair x (TPred prop x)))
            (strictP :: TPred prop (TPred prop x))
            (eq12 :: TPred prop (TriTriple x x (TPred prop x)))
            (ev13 :: TPred prop (TriTriple x x (TPred prop x)))
            (ev23 :: TPred prop (TriTriple x x (TPred prop x)))
            (mEqEv :: TPred prop (TriTriple x x (TPred prop x)))
            (extImp :: TPred prop (TriTriple x x (TPred prop x)))
            (extP :: TPred prop (TPred prop x))
            (domP :: TPred prop (TPred prop x))
            (pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
            (pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
            (pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
            (pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
            (pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
            (allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
            (dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
            (dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
            (dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
            (eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))).
        reidxR (TriPair x (TPred prop x)) prop (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (AllOk prop) (EvalPredRel prop x) tr evTr ->
        TriPowStrictSpec prop impR reidxR allR x okX eqX evTr eqXX strictImp strictP ->
        TriPowExtSpec prop meetR impR reidxR allR x okX eqX evTr eq12 ev13 ev23 mEqEv extImp extP ->
        meetR (TPred prop x) (AllOk (TPred prop x)) strictP extP domP ->
        reidxR (TriTriple x (TPred prop x) (TPred prop x)) (TriPair x (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (Proj12Rel x (TPred prop x) (TPred prop x)) evTr pe12 ->
        reidxR (TriTriple x (TPred prop x) (TPred prop x)) (TriPair x (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (Proj13Rel x (TPred prop x) (TPred prop x)) evTr pe13 ->
        TriIffSpec prop meetR impR (TriTriple x (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) pe12 pe13 pImp12 pImp21 pIff ->
        allR (TriTriple x (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) pIff allIff ->
        reidxR (TriPair (TPred prop x) (TPred prop x)) (TPred prop x) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (AllOk (TPred prop x)) (FstRel (TPred prop x) (TPred prop x)) domP dom1 ->
        reidxR (TriPair (TPred prop x) (TPred prop x)) (TPred prop x) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (AllOk (TPred prop x)) (SndRel (TPred prop x) (TPred prop x)) domP dom2 ->
        meetR (TriPair (TPred prop x) (TPred prop x)) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) dom1 dom2 dom12 ->
        meetR (TriPair (TPred prop x) (TPred prop x)) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) dom12 allIff eqPow ->
        TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow

-- | Rank-2 CPS builder for 'TriPowEqSpec'.
withTriPowObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {ans :: Type}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    ( forall
        (evTr :: TPred prop (TriPair x (TPred prop x)))
        (eqXX :: TPred prop (TriPair x (TPred prop x)))
        (strictImp :: TPred prop (TriPair x (TPred prop x)))
        (strictP :: TPred prop (TPred prop x))
        (eq12 :: TPred prop (TriTriple x x (TPred prop x)))
        (ev13 :: TPred prop (TriTriple x x (TPred prop x)))
        (ev23 :: TPred prop (TriTriple x x (TPred prop x)))
        (mEqEv :: TPred prop (TriTriple x x (TPred prop x)))
        (extImp :: TPred prop (TriTriple x x (TPred prop x)))
        (extP :: TPred prop (TPred prop x))
        (domP :: TPred prop (TPred prop x))
        (pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
        (pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
        (pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
        (pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
        (pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
        (allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
        (dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
        (dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
        (dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
        (eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))).
      TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
      ans
    ) ->
    ans
withTriPowObj tp _ k =
    let hpXP = trFiber tp @(TriPair x (TPred prop x)) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x)))
        hpXXP = trFiber tp @(TriTriple x x (TPred prop x)) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x)))
        hpP = trFiber tp @(TPred prop x) @(AllOk (TPred prop x))
        hpPP = trFiber tp @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        evFun = evalPredSetFun @prop @x @okX
        dfXP = diagFstSetFun @x @(TPred prop x) @okX @(AllOk (TPred prop x))
        sndXP = sndSetFun @x @(TPred prop x) @okX @(AllOk (TPred prop x))
        p12XXP = proj12SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p13XXP = proj13SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p23XXP = proj23SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p3XXP = proj3SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p12XPP = proj12SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13XPP = proj13SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23XPP = proj23SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        fstPP = fstSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        sndPP = sndSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
     in case (trReidxTot tp @(TriPair x (TPred prop x)) @prop @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(AllOk prop) @(EvalPredRel prop x) @tr evFun, trReidxTot tp @(TriPair x (TPred prop x)) @(TriPair x x) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(PairOk x x okX okX) @(DiagFstRel x (TPred prop x)) @eqX dfXP, trReidxTot tp @(TriTriple x x (TPred prop x)) @(TriPair x x) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairOk x x okX okX) @(Proj12Rel x x (TPred prop x)) @eqX p12XXP) of
            (MkSomeTriposPred @evTr rEvTr, MkSomeTriposPred @eqXX rEqXX, MkSomeTriposPred @eq12 rEq12) ->
                case (hpImp hpXP (allOk @evTr) (allOk @eqXX), trReidxTot tp @(TriTriple x x (TPred prop x)) @(TriPair x (TPred prop x)) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(Proj13Rel x x (TPred prop x)) @evTr p13XXP, trReidxTot tp @(TriTriple x x (TPred prop x)) @(TriPair x (TPred prop x)) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(Proj23Rel x x (TPred prop x)) @evTr p23XXP) of
                    (MkSomeImp @strictImp _ irStrict, MkSomeTriposPred @ev13 rEv13, MkSomeTriposPred @ev23 rEv23) ->
                        case (trForallTot tp @(TriPair x (TPred prop x)) @(TPred prop x) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(AllOk (TPred prop x)) @(SndRel x (TPred prop x)) @strictImp sndXP, hpMeet hpXXP (allOk @eq12) (allOk @ev13)) of
                            (MkSomeTriposPred @strictP aStrict, MkSomeMeet @mEqEv _ mrEqEv _) ->
                                case hpImp hpXXP (allOk @mEqEv) (allOk @ev23) of
                                    MkSomeImp @extImp _ irExt ->
                                        case trForallTot tp @(TriTriple x x (TPred prop x)) @(TPred prop x) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(AllOk (TPred prop x)) @(Proj3Rel x x (TPred prop x)) @extImp p3XXP of
                                            MkSomeTriposPred @extP aExt ->
                                                case hpMeet hpP (allOk @strictP) (allOk @extP) of
                                                    MkSomeMeet @domP _ mrDom _ ->
                                                        case (trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriPair x (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(Proj12Rel x (TPred prop x) (TPred prop x)) @evTr p12XPP, trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriPair x (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(Proj13Rel x (TPred prop x) (TPred prop x)) @evTr p13XPP, trReidxTot tp @(TriPair (TPred prop x) (TPred prop x)) @(TPred prop x) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(AllOk (TPred prop x)) @(FstRel (TPred prop x) (TPred prop x)) @domP fstPP, trReidxTot tp @(TriPair (TPred prop x) (TPred prop x)) @(TPred prop x) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(AllOk (TPred prop x)) @(SndRel (TPred prop x) (TPred prop x)) @domP sndPP) of
                                                            (MkSomeTriposPred @pe12 rPE12, MkSomeTriposPred @pe13 rPE13, MkSomeTriposPred @dom1 rDom1, MkSomeTriposPred @dom2 rDom2) ->
                                                                case (triIffTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @pe12 @pe13, hpMeet hpPP (allOk @dom1) (allOk @dom2)) of
                                                                    (MkSome3 @_ @_ @pIff iffP, MkSomeMeet @dom12 _ mrDom12 _) ->
                                                                        case trForallTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel x (TPred prop x) (TPred prop x)) @pIff p23XPP of
                                                                            MkSomeTriposPred @allIff aAllIff ->
                                                                                case hpMeet hpPP (allOk @dom12) (allOk @allIff) of
                                                                                    MkSomeMeet _ mrEqPow _ ->
                                                                                        k (MkTriPowEqSpec rEvTr (MkTriPowStrictSpec rEqXX irStrict aStrict) (MkTriPowExtSpec rEq12 rEv13 rEv23 mrEqEv irExt aExt) mrDom rPE12 rPE13 iffP aAllIff rDom1 rDom2 mrDom12 mrEqPow)

{- | Auxiliary projection @(x, p1, p2) |-> (x, p2, p1)@ for 'triPowObj' symmetry.
Reuses 'Swap23Rel' from "Data.Category.Tripos.Topos.Limits.Dependent".
| Auxiliary projection @(x, p1, p2, p3) |-> (x, p2, p3)@ is 'Q134Rel'.
| Auxiliary projection @(x, p1, p2, p3) |-> (x, p1, p3)@ is 'Q124Rel'.
| Auxiliary projection @(x, p1, p2, p3) |-> (x, p1, p2)@ is 'Q123Rel'.
| Auxiliary projection @(x, p1, p2, p3) |-> (p1, p2, p3)@ is 'Q234Rel'.
-}

-- | Power object @P(X) = (TPred prop x, eqPow)@ in @Set[P]@.
triPowObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriObj prop ent meetR reidxR (TPred prop x) (AllOk (TPred prop x)) eqPow
triPowObj tp (MkTriPowEqSpec _ _ _ _ rPE12 rPE13 iffP aAllIff rDom1 rDom2 mrDom12 mrEqPow) =
    let hpPP = trFiber tp @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        hpPPP = trFiber tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        hpXPP = trFiber tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        hpQ = trFiber tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        swPP = swapSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        sw23XPP = swap23SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        fstPP = fstSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        sndPP = sndSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p12XPP = proj12SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13XPP = proj13SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23XPP = proj23SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p12PPP = proj12SetFun @(TPred prop x) @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23PPP = proj23SetFun @(TPred prop x) @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13PPP = proj13SetFun @(TPred prop x) @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q123 = q123SetFun @x @(TPred prop x) @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q134 = q134SetFun @x @(TPred prop x) @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q124 = q124SetFun @x @(TPred prop x) @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q234 = q234SetFun @x @(TPred prop x) @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        pbSw :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriTriple x (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (SwapRel (TPred prop x) (TPred prop x)) (Swap23Rel x (TPred prop x) (TPred prop x)) (Proj23Rel x (TPred prop x) (TPred prop x))
        pbSw =
            MkSetPullback
                { spF = p23XPP
                , spG = swPP
                , spP1 = sw23XPP
                , spP2 = p23XPP
                , spComm = \_ MkSwap23Rel MkProj23Rel MkProj23Rel MkSwapRel -> Refl
                , spFill = \(MkTripleOk ox _ _) (MkPairOk _ _) MkProj23Rel MkSwapRel -> MkSomePbWitness (MkTripleOk ox MkAllOk MkAllOk) MkSwap23Rel MkProj23Rel
                }
        pbT1 :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (Proj12Rel (TPred prop x) (TPred prop x) (TPred prop x)) (Q123Rel x (TPred prop x) (TPred prop x) (TPred prop x)) (Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x))
        pbT1 =
            MkSetPullback
                { spF = p23XPP
                , spG = p12PPP
                , spP1 = q123
                , spP2 = q234
                , spComm = \_ MkQ123Rel MkQ234Rel MkProj23Rel MkProj12Rel -> Refl
                , spFill = \(MkTripleOk ox _ _) (MkTripleOk _ _ _) MkProj23Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ox MkAllOk MkAllOk MkAllOk) MkQ123Rel MkQ234Rel
                }
        pbT2 :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (Proj23Rel (TPred prop x) (TPred prop x) (TPred prop x)) (Q134Rel x (TPred prop x) (TPred prop x) (TPred prop x)) (Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x))
        pbT2 =
            MkSetPullback
                { spF = p23XPP
                , spG = p23PPP
                , spP1 = q134
                , spP2 = q234
                , spComm = \_ MkQ134Rel MkQ234Rel MkProj23Rel MkProj23Rel -> Refl
                , spFill = \(MkTripleOk ox _ _) (MkTripleOk _ _ _) MkProj23Rel MkProj23Rel -> MkSomePbWitness (MkQuadOk ox MkAllOk MkAllOk MkAllOk) MkQ134Rel MkQ234Rel
                }
        pbT3 :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (Proj13Rel (TPred prop x) (TPred prop x) (TPred prop x)) (Q124Rel x (TPred prop x) (TPred prop x) (TPred prop x)) (Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x))
        pbT3 =
            MkSetPullback
                { spF = p23XPP
                , spG = p13PPP
                , spP1 = q124
                , spP2 = q234
                , spComm = \_ MkQ124Rel MkQ234Rel MkProj23Rel MkProj13Rel -> Refl
                , spFill = \(MkTripleOk ox _ _) (MkTripleOk _ _ _) MkProj23Rel MkProj13Rel -> MkSomePbWitness (MkQuadOk ox MkAllOk MkAllOk MkAllOk) MkQ124Rel MkQ234Rel
                }
     in MkTriObj
            { toSym = \rSwEq ->
                case (trReidxTot tp @(TriPair (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(SwapRel (TPred prop x) (TPred prop x)) @dom12 swPP, trReidxTot tp @(TriPair (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(SwapRel (TPred prop x) (TPred prop x)) @allIff swPP, trReidxTot tp @(TriPair (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(SwapRel (TPred prop x) (TPred prop x)) @dom1 swPP, trReidxTot tp @(TriPair (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(SwapRel (TPred prop x) (TPred prop x)) @dom2 swPP) of
                    (MkSomeTriposPred @swD12 rSwD12, MkSomeTriposPred @swAll rSwAll, MkSomeTriposPred @swD1 rSwD1, MkSomeTriposPred @swD2 rSwD2) ->
                        case (hpMeet hpPP (allOk @swD1) (allOk @swD2), hpMeet hpPP (allOk @swD12) (allOk @swAll), trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Swap23Rel x (TPred prop x) (TPred prop x)) @pIff sw23XPP, trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Swap23Rel x (TPred prop x) (TPred prop x)) @pe12 sw23XPP, trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Swap23Rel x (TPred prop x) (TPred prop x)) @pe13 sw23XPP) of
                            (MkSomeMeet _ mrSwD _, MkSomeMeet _ mrSw _, MkSomeTriposPred @swIff rSwIff, MkSomeTriposPred @swE1 rSwE1, MkSomeTriposPred @swE2 rSwE2) ->
                                case (trForallTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel x (TPred prop x) (TPred prop x)) @swIff p23XPP, triIffTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @swE1 @swE2) of
                                    (MkSomeTriposPred aSwAll, MkSome3 iffSw) ->
                                        case (hpMeet hpXPP (allOk @pIff) (allOk @swE1), hpMeet hpXPP (allOk @pIff) (allOk @swE2)) of
                                            (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                                let toSwD1 = hpTrans hpPP (triMeetL tp mrEqPow) (hpTrans hpPP (triMeetR tp mrDom12) (preFwd (triReidxCompExt tp swPP fstPP sndPP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkSwapRel MkFstRel) (\_ (MkTriCompRel MkSwapRel MkFstRel) -> MkSndRel)) rDom1 rSwD1 rDom2)))
                                                    toSwD2 = hpTrans hpPP (triMeetL tp mrEqPow) (hpTrans hpPP (triMeetL tp mrDom12) (preFwd (triReidxCompExt tp swPP sndPP fstPP (MkSetFunExtEq (\(MkPairOk _ _) MkFstRel -> MkTriCompRel MkSwapRel MkSndRel) (\_ (MkTriCompRel MkSwapRel MkSndRel) -> MkFstRel)) rDom2 rSwD2 rDom1)))
                                                    toSwD12 = hpTrans hpPP (triMeetIntro tp mrSwD toSwD1 toSwD2) (preBwd (triReidxMeetEq tp swPP mrDom12 rSwD1 rSwD2 rSwD12 mrSwD))
                                                    e1 = triReidxCompExt tp sw23XPP p12XPP p13XPP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap23Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj12Rel) -> MkProj13Rel)) rPE12 rSwE1 rPE13
                                                    e2 = triReidxCompExt tp sw23XPP p13XPP p12XPP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj12Rel -> MkTriCompRel MkSwap23Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj13Rel) -> MkProj12Rel)) rPE13 rSwE2 rPE12
                                                    iffToSwIff = hpTrans hpXPP (triIffIntro tp iffSw m1 (hpTrans hpXPP (triIffElimR tp iffP (triMeetL tp m1) (hpTrans hpXPP (triMeetR tp m1) (preBwd e1))) (preFwd e2)) m2 (hpTrans hpXPP (triIffElimL tp iffP (triMeetL tp m2) (hpTrans hpXPP (triMeetR tp m2) (preBwd e2))) (preFwd e1))) (preBwd (triIffReidx tp sw23XPP iffP rSwE1 rSwE2 rSwIff iffSw))
                                                    toSwAll = hpTrans hpPP (triMeetR tp mrEqPow) (hpTrans hpPP (triposForallMono tp p23XPP aAllIff aSwAll iffToSwIff) (preBwd (trBCForall tp pbSw rSwIff aSwAll aAllIff rSwAll)))
                                                 in hpTrans hpPP (triMeetIntro tp mrSw toSwD12 toSwAll) (preBwd (triReidxMeetEq tp swPP mrEqPow rSwD12 rSwAll rSwEq mrSw))
            , toTrans = \r12 r23 r13 mr1223 ->
                case (trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj12Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom12 p12PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj12Rel (TPred prop x) (TPred prop x) (TPred prop x)) @allIff p12PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom12 p23PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel (TPred prop x) (TPred prop x) (TPred prop x)) @allIff p23PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj13Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom12 p13PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj13Rel (TPred prop x) (TPred prop x) (TPred prop x)) @allIff p13PPP) of
                    (MkSomeTriposPred @d12 rD12, MkSomeTriposPred @a12 rA12, MkSomeTriposPred @d23 rD23, MkSomeTriposPred @a23 rA23, MkSomeTriposPred @d13 rD13, MkSomeTriposPred @a13 rA13) ->
                        case (hpMeet hpPPP (allOk @d12) (allOk @a12), hpMeet hpPPP (allOk @d23) (allOk @a23), hpMeet hpPPP (allOk @d13) (allOk @a13), trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj12Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom1 p12PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj12Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom2 p12PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom1 p23PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom2 p23PPP) of
                            (MkSomeMeet _ mr12 _, MkSomeMeet _ mr23 _, MkSomeMeet _ mr13 _, MkSomeTriposPred @da1 rDa1, MkSomeTriposPred @da2 rDa2, MkSomeTriposPred @db1 rDb1, MkSomeTriposPred @db2 rDb2) ->
                                case (hpMeet hpPPP (allOk @da1) (allOk @da2), hpMeet hpPPP (allOk @db1) (allOk @db2), trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj13Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom1 p13PPP, trReidxTot tp @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj13Rel (TPred prop x) (TPred prop x) (TPred prop x)) @dom2 p13PPP) of
                                    (MkSomeMeet _ mrDa _, MkSomeMeet _ mrDb _, MkSomeTriposPred @dc1 rDc1, MkSomeTriposPred @dc2 rDc2) ->
                                        case (hpMeet hpPPP (allOk @dc1) (allOk @dc2), trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q123Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pIff q123, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pIff q134, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q124Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pIff q124) of
                                            (MkSomeMeet _ mrDc _, MkSomeTriposPred @qi12 rQI12, MkSomeTriposPred @qi23 rQI23, MkSomeTriposPred @qi13 rQI13) ->
                                                case (trForallTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @qi12 q234, trForallTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @qi23 q234, trForallTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @qi13 q234, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @_ q234) of
                                                    (MkSomeTriposPred @allQ12 aQ12, MkSomeTriposPred @allQ23 aQ23, MkSomeTriposPred aQ13, MkSomeTriposPred @qM rQM) ->
                                                        case (trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @allQ12 q234, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk (TPred prop x) (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @allQ23 q234, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q123Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pe12 q123, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q123Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pe13 q123, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pe12 q134, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pe13 q134) of
                                                            (MkSomeTriposPred rQA12, MkSomeTriposPred rQA23, MkSomeTriposPred @e1a rE1a, MkSomeTriposPred @e2a rE2a, MkSomeTriposPred @e2b rE2b, MkSomeTriposPred @e3b rE3b) ->
                                                                case (trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q124Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pe12 q124, trReidxTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q124Rel x (TPred prop x) (TPred prop x) (TPred prop x)) @pe13 q124) of
                                                                    (MkSomeTriposPred @e1c rE1c, MkSomeTriposPred @e3c rE3c) ->
                                                                        case (triIffTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @e1a @e2a, triIffTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @e2b @e3b, triIffTot tp @(TriQuad x (TPred prop x) (TPred prop x) (TPred prop x)) @(QuadOk x (TPred prop x) (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @e1c @e3c) of
                                                                            (MkSome3 iff12, MkSome3 iff23, MkSome3 iff13) ->
                                                                                case (hpMeet hpQ (allOk @qM) (allOk @e1c), hpMeet hpQ (allOk @qM) (allOk @e3c)) of
                                                                                    (MkSomeMeet _ m1 _, MkSomeMeet _ m3 _) ->
                                                                                        let sp12 = hpTrans hpPPP (triMeetL tp mr1223) (preFwd (triReidxMeetEq tp p12PPP mrEqPow rD12 rA12 r12 mr12))
                                                                                            sp23 = hpTrans hpPPP (triMeetR tp mr1223) (preFwd (triReidxMeetEq tp p23PPP mrEqPow rD23 rA23 r23 mr23))
                                                                                            toDc1 = hpTrans hpPPP sp12 (hpTrans hpPPP (triMeetL tp mr12) (hpTrans hpPPP (preFwd (triReidxMeetEq tp p12PPP mrDom12 rDa1 rDa2 rD12 mrDa)) (hpTrans hpPPP (triMeetL tp mrDa) (preFwd (triReidxSquare tp p12PPP fstPP p13PPP fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkFstRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\_ (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkFstRel)) rDom1 rDa1 rDom1 rDc1)))))
                                                                                            toDc2 = hpTrans hpPPP sp23 (hpTrans hpPPP (triMeetL tp mr23) (hpTrans hpPPP (preFwd (triReidxMeetEq tp p23PPP mrDom12 rDb1 rDb2 rD23 mrDb)) (hpTrans hpPPP (triMeetR tp mrDb) (preFwd (triReidxSquare tp p23PPP sndPP p13PPP sndPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rDom2 rDb2 rDom2 rDc2)))))
                                                                                            toD13 = hpTrans hpPPP (triMeetIntro tp mrDc toDc1 toDc2) (preBwd (triReidxMeetEq tp p13PPP mrDom12 rDc1 rDc2 rD13 mrDc))
                                                                                            toQ12 = hpTrans hpQ (trReidxMono tp q234 rQM rQA12 (hpTrans hpPPP sp12 (hpTrans hpPPP (triMeetR tp mr12) (preFwd (trBCForall tp pbT1 rQI12 aQ12 aAllIff rA12))))) (hpTrans hpQ (trForallAdjFwd tp q234 aQ12 rQA12 (hpRefl hpPPP (allOk @allQ12))) (preFwd (triIffReidx tp q123 iffP rE1a rE2a rQI12 iff12)))
                                                                                            toQ23 = hpTrans hpQ (trReidxMono tp q234 rQM rQA23 (hpTrans hpPPP sp23 (hpTrans hpPPP (triMeetR tp mr23) (preFwd (trBCForall tp pbT2 rQI23 aQ23 aAllIff rA23))))) (hpTrans hpQ (trForallAdjFwd tp q234 aQ23 rQA23 (hpRefl hpPPP (allOk @allQ23))) (preFwd (triIffReidx tp q134 iffP rE2b rE3b rQI23 iff23)))
                                                                                            e1 = triReidxSquare tp q123 p12XPP q124 p12XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj12Rel)) rPE12 rE1a rPE12 rE1c
                                                                                            e2 = triReidxSquare tp q123 p13XPP q134 p12XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel)) rPE13 rE2a rPE12 rE2b
                                                                                            e3 = triReidxSquare tp q134 p13XPP q124 p13XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel)) rPE13 rE3b rPE13 rE3c
                                                                                            fwd = hpTrans hpQ (triIffElimL tp iff23 (hpTrans hpQ (triMeetL tp m1) toQ23) (hpTrans hpQ (triIffElimL tp iff12 (hpTrans hpQ (triMeetL tp m1) toQ12) (hpTrans hpQ (triMeetR tp m1) (preBwd e1))) (preFwd e2))) (preFwd e3)
                                                                                            bwd = hpTrans hpQ (triIffElimR tp iff12 (hpTrans hpQ (triMeetL tp m3) toQ12) (hpTrans hpQ (triIffElimR tp iff23 (hpTrans hpQ (triMeetL tp m3) toQ23) (hpTrans hpQ (triMeetR tp m3) (preBwd e3))) (preBwd e2))) (preFwd e1)
                                                                                            toQI13 = hpTrans hpQ (triIffIntro tp iff13 m1 fwd m3 bwd) (preBwd (triIffReidx tp q124 iffP rE1c rE3c rQI13 iff13))
                                                                                            toA13 = hpTrans hpPPP (trForallAdjBwd tp q234 aQ13 rQM toQI13) (preBwd (trBCForall tp pbT3 rQI13 aQ13 aAllIff rA13))
                                                                                         in hpTrans hpPPP (triMeetIntro tp mr13 toD13 toA13) (preBwd (triReidxMeetEq tp p13PPP mrEqPow rD13 rA13 r13 mr13))
            }

-- | Auxiliary projection @((x1, p1), (x2, p2)) |-> (x1, x2, p1)@ for 'triPowEvalExt'.
data PairPowExtRel (x :: Type) (p :: Type) (a :: TriPair (TriPair x p) (TriPair x p)) (b :: TriTriple x x p) where
    MkPairPowExtRel :: forall {x :: Type} {p :: Type} {x1 :: x} {p1 :: p} {x2 :: x} {p2 :: p}. PairPowExtRel x p (MkTriPair (MkTriPair x1 p1) (MkTriPair x2 p2)) (MkTriTriple x1 x2 p1)

-- | Auxiliary projection @((x1, p1), (x2, p2)) |-> (x2, p1, p2)@ for 'triPowEvalExt'.
data PairPowIffRel (x :: Type) (p :: Type) (a :: TriPair (TriPair x p) (TriPair x p)) (b :: TriTriple x p p) where
    MkPairPowIffRel :: forall {x :: Type} {p :: Type} {x1 :: x} {p1 :: p} {x2 :: x} {p2 :: p}. PairPowIffRel x p (MkTriPair (MkTriPair x1 p1) (MkTriPair x2 p2)) (MkTriTriple x2 p1 p2)

-- | Auxiliary projection @((x1, p1), (x2, p2)) |-> p1@ for 'triPowEvalExt'.
data PairPowP1Rel (x :: Type) (p :: Type) (a :: TriPair (TriPair x p) (TriPair x p)) (b :: p) where
    MkPairPowP1Rel :: forall {x :: Type} {p :: Type} {x1 :: x} {p1 :: p} {x2 :: x} {p2 :: p}. PairPowP1Rel x p (MkTriPair (MkTriPair x1 p1) (MkTriPair x2 p2)) p1

-- | Membership predicate @evTr@ is extensional over @X x P(X)@: @eqProd((x1, p1), (x2, p2)) /\ evTr(x1, p1) |- evTr(x2, p2)@.
triPowEvalExt ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {peX :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {peP :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqProd :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {ev1 :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqMem :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {ev2 :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR x (TPred prop x) okX (AllOk (TPred prop x)) eqX eqPow peX peP eqProd ->
    TriSubObjSpec prop meetR reidxR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqProd evTr ev1 eqMem ->
    reidxR (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) (TriPair x (TPred prop x)) (PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (SndRel (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) evTr ev2 ->
    ent (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) (PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) eqMem ev2
triPowEvalExt tp (MkTriPowEqSpec _ _ (MkTriPowExtSpec rEq12 rEv13 rEv23 mrEqEv irExt aExt) mrDom rPE12 rPE13 iffP aAllIff rDom1 _ mrDom12 mrEqPow) (MkTriProdEqSpec rPeX rPeP mrProd) (MkTriSubObjSpec rEv1 mrMem) rEv2 =
    let hp = trFiber tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))))
        hpP = trFiber tp @(TPred prop x) @(AllOk (TPred prop x))
        hpPP = trFiber tp @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        ppFst = ppFstSetFun @x @(TPred prop x) @okX @(AllOk (TPred prop x))
        ppSnd = ppSndSetFun @x @(TPred prop x) @okX @(AllOk (TPred prop x))
        fstXP2 = fstSetFun @(TriPair x (TPred prop x)) @(TriPair x (TPred prop x)) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x)))
        sndXP2 = sndSetFun @(TriPair x (TPred prop x)) @(TriPair x (TPred prop x)) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x)))
        fstPP = fstSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p12XXP = proj12SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p13XXP = proj13SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p23XXP = proj23SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p3XXP = proj3SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
        p12XPP = proj12SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13XPP = proj13SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23XPP = proj23SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        extMap :: SetFun (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) (TriTriple x x (TPred prop x)) (PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) (PairPowExtRel x (TPred prop x))
        extMap = MkSetFun (\(MkPairOk (MkPairOk ox1 _) (MkPairOk ox2 _)) -> MkSomeRelOut (MkTripleOk ox1 ox2 MkAllOk) MkPairPowExtRel) (\_ MkPairPowExtRel MkPairPowExtRel -> Refl) (\(MkPairOk (MkPairOk ox1 _) (MkPairOk ox2 _)) MkPairPowExtRel -> MkTripleOk ox1 ox2 MkAllOk)
        iffMap :: SetFun (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) (TriTriple x (TPred prop x) (TPred prop x)) (PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairPowIffRel x (TPred prop x))
        iffMap = MkSetFun (\(MkPairOk (MkPairOk _ _) (MkPairOk ox2 _)) -> MkSomeRelOut (MkTripleOk ox2 MkAllOk MkAllOk) MkPairPowIffRel) (\_ MkPairPowIffRel MkPairPowIffRel -> Refl) (\(MkPairOk (MkPairOk _ _) (MkPairOk ox2 _)) MkPairPowIffRel -> MkTripleOk ox2 MkAllOk MkAllOk)
        p1Map :: SetFun (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) (TPred prop x) (PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) (AllOk (TPred prop x)) (PairPowP1Rel x (TPred prop x))
        p1Map = MkSetFun (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) -> MkSomeRelOut MkAllOk MkPairPowP1Rel) (\_ MkPairPowP1Rel MkPairPowP1Rel -> Refl) (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkPairPowP1Rel -> MkAllOk)
     in case (trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PPSndRel x (TPred prop x)) @dom12 ppSnd, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PPSndRel x (TPred prop x)) @allIff ppSnd, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PPSndRel x (TPred prop x)) @dom1 ppSnd, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PPSndRel x (TPred prop x)) @dom2 ppSnd) of
            (MkSomeTriposPred @sD12 rSD12, MkSomeTriposPred @sAll rSAll, MkSomeTriposPred @sD1 rSD1, MkSomeTriposPred @sD2 rSD2) ->
                case (hpMeet hp (allOk @sD12) (allOk @sAll), hpMeet hp (allOk @sD1) (allOk @sD2), trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TPred prop x) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(AllOk (TPred prop x)) @(PairPowP1Rel x (TPred prop x)) @domP p1Map, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TPred prop x) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(AllOk (TPred prop x)) @(PairPowP1Rel x (TPred prop x)) @extP p1Map) of
                    (MkSomeMeet _ mrSP _, MkSomeMeet _ mrSD _, MkSomeTriposPred rP1Dom, MkSomeTriposPred rP1Ext) ->
                        case (trReidxTot tp @(TriTriple x x (TPred prop x)) @(TPred prop x) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(AllOk (TPred prop x)) @(Proj3Rel x x (TPred prop x)) @extP p3XXP, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x x (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairPowExtRel x (TPred prop x)) @eq12 extMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x x (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairPowExtRel x (TPred prop x)) @ev13 extMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x x (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairPowExtRel x (TPred prop x)) @ev23 extMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x x (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairPowExtRel x (TPred prop x)) @mEqEv extMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x x (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairPowExtRel x (TPred prop x)) @extImp extMap) of
                            (MkSomeTriposPred @p3Ext rP3Ext, MkSomeTriposPred @eEq rEEq, MkSomeTriposPred @eEv1 rEEv1, MkSomeTriposPred @eEv2 rEEv2, MkSomeTriposPred @eMEqEv rEMEqEv, MkSomeTriposPred rEImp) ->
                                case (trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x x (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(PairPowExtRel x (TPred prop x)) @p3Ext extMap, hpMeet hp (allOk @eEq) (allOk @eEv1), hpImp hp (allOk @eMEqEv) (allOk @eEv2), trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel x (TPred prop x) (TPred prop x)) @allIff p23XPP) of
                                    (MkSomeTriposPred rEP3Ext, MkSomeMeet _ mrEEqEv _, MkSomeImp _ irEImp, MkSomeTriposPred @p23All rP23All) ->
                                        case (trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairPowIffRel x (TPred prop x)) @p23All iffMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairPowIffRel x (TPred prop x)) @pIff iffMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairPowIffRel x (TPred prop x)) @pe12 iffMap, trReidxTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(TriTriple x (TPred prop x) (TPred prop x)) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairPowIffRel x (TPred prop x)) @pe13 iffMap) of
                                            (MkSomeTriposPred rIP23All, MkSomeTriposPred rIIff, MkSomeTriposPred @iE1 rIE1, MkSomeTriposPred @iE2 rIE2) ->
                                                case triIffTot tp @(TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x))) @(PairOk (TriPair x (TPred prop x)) (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x)))) @iE1 @iE2 of
                                                    MkSome3 iffLocal ->
                                                        let splitP = hpTrans hp (triMeetL tp mrMem) (hpTrans hp (triMeetR tp mrProd) (preFwd (triReidxMeetEq tp ppSnd mrEqPow rSD12 rSAll rPeP mrSP)))
                                                            toExt1 = hpTrans hp splitP (hpTrans hp (triMeetL tp mrSP) (hpTrans hp (preFwd (triReidxMeetEq tp ppSnd mrDom12 rSD1 rSD2 rSD12 mrSD)) (hpTrans hp (triMeetL tp mrSD) (hpTrans hp (preBwd (triReidxCompExt tp ppSnd fstPP p1Map (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkPairPowP1Rel -> MkTriCompRel MkPPSndRel MkFstRel) (\_ (MkTriCompRel MkPPSndRel MkFstRel) -> MkPairPowP1Rel)) rDom1 rSD1 rP1Dom)) (hpTrans hp (trReidxMono tp p1Map rP1Dom rP1Ext (triMeetR tp mrDom)) (preFwd (triReidxCompExt tp extMap p3XXP p1Map (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkPairPowP1Rel -> MkTriCompRel MkPairPowExtRel MkProj3Rel) (\_ (MkTriCompRel MkPairPowExtRel MkProj3Rel) -> MkPairPowP1Rel)) rP3Ext rEP3Ext rP1Ext)))))))
                                                            toEImp = hpTrans hp toExt1 (hpTrans hp (trReidxMono tp extMap rEP3Ext rEImp (trForallAdjFwd tp p3XXP aExt rP3Ext (hpRefl hpP (allOk @extP)))) (preFwd (triReidxImpEq tp extMap irExt rEMEqEv rEEv2 rEImp irEImp)))
                                                            toEEq = hpTrans hp (triMeetL tp mrMem) (hpTrans hp (triMeetL tp mrProd) (preFwd (triReidxCompExt tp extMap p12XXP ppFst (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkPPFstRel -> MkTriCompRel MkPairPowExtRel MkProj12Rel) (\_ (MkTriCompRel MkPairPowExtRel MkProj12Rel) -> MkPPFstRel)) rEq12 rEEq rPeX)))
                                                            toEEv1 = hpTrans hp (triMeetR tp mrMem) (preFwd (triReidxCompExt tp extMap p13XXP fstXP2 (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkFstRel -> MkTriCompRel MkPairPowExtRel MkProj13Rel) (\_ (MkTriCompRel MkPairPowExtRel MkProj13Rel) -> MkFstRel)) rEv13 rEEv1 rEv1))
                                                            toEvX2P1 = triImpElim tp irEImp toEImp (hpTrans hp (triMeetIntro tp mrEEqEv toEEq toEEv1) (preBwd (triReidxMeetEq tp extMap mrEqEv rEEq rEEv1 rEMEqEv mrEEqEv)))
                                                            toIIff = hpTrans hp splitP (hpTrans hp (triMeetR tp mrSP) (hpTrans hp (preFwd (triReidxCompExt tp iffMap p23XPP ppSnd (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkPPSndRel -> MkTriCompRel MkPairPowIffRel MkProj23Rel) (\_ (MkTriCompRel MkPairPowIffRel MkProj23Rel) -> MkPPSndRel)) rP23All rIP23All rSAll)) (hpTrans hp (trReidxMono tp iffMap rIP23All rIIff (trForallAdjFwd tp p23XPP aAllIff rP23All (hpRefl hpPP (allOk @allIff)))) (preFwd (triIffReidx tp iffMap iffP rIE1 rIE2 rIIff iffLocal)))))
                                                            toIE1 = hpTrans hp toEvX2P1 (preFwd (triReidxSquare tp extMap p23XXP iffMap p12XPP (MkSetFunExtEq (\_ (MkTriCompRel MkPairPowExtRel MkProj23Rel) -> MkTriCompRel MkPairPowIffRel MkProj12Rel) (\_ (MkTriCompRel MkPairPowIffRel MkProj12Rel) -> MkTriCompRel MkPairPowExtRel MkProj23Rel)) rEv23 rEEv2 rPE12 rIE1))
                                                         in hpTrans hp (triIffElimL tp iffLocal toIIff toIE1) (preBwd (triReidxCompExt tp iffMap p13XPP sndXP2 (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) MkSndRel -> MkTriCompRel MkPairPowIffRel MkProj13Rel) (\_ (MkTriCompRel MkPairPowIffRel MkProj13Rel) -> MkSndRel)) rPE13 rIE2 rEv2))

-- | Membership subobject @E_X >-> X x P(X)@ as a sub-PER of @X x P(X)@.
triMemObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {peX :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {peP :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqProd :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {ev1 :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqMem :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR x (TPred prop x) okX (AllOk (TPred prop x)) eqX eqPow peX peP eqProd ->
    TriSubObjSpec prop meetR reidxR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqProd evTr ev1 eqMem ->
    TriObj prop ent meetR reidxR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqMem
triMemObj tp objX powSp prodSp subSp =
    let objProd = triProdObj tp objX (triPowObj tp powSp) prodSp
     in triSubObj tp objProd subSp (\rEv2 -> triPowEvalExt tp powSp prodSp subSp rEv2)

-- | Membership inclusion @in_X : E_X -> X x P(X)@.
triMemInclMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {peX :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {peP :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqProd :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {ev1 :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqMem :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR x (TPred prop x) okX (AllOk (TPred prop x)) eqX eqPow peX peP eqProd ->
    TriSubObjSpec prop meetR reidxR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqProd evTr ev1 eqMem ->
    TriMor prop ent meetR reidxR exR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqMem (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqProd eqMem
triMemInclMor tp objX powSp prodSp subSp =
    triSubInclMor tp (triProdObj tp objX (triPowObj tp powSp) prodSp) subSp (triMemObj tp objX powSp prodSp subSp)

-- | Membership inclusion @in_X : E_X -> X x P(X)@ is a monomorphism.
triMemInclIsMono ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {peX :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {peP :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqProd :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {ev1 :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}
        {eqMem :: TPred prop (TriPair (TriPair x (TPred prop x)) (TriPair x (TPred prop x)))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR x (TPred prop x) okX (AllOk (TPred prop x)) eqX eqPow peX peP eqProd ->
    TriSubObjSpec prop meetR reidxR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqProd evTr ev1 eqMem ->
    TriIsMono prop ent meetR reidxR exR (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqMem (TriPair x (TPred prop x)) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) eqProd eqMem
triMemInclIsMono tp objX powSp prodSp subSp =
    triSubInclIsMono tp (triProdObj tp objX (triPowObj tp powSp) prodSp) subSp (triMemObj tp objX powSp prodSp subSp)

{- | Specification of the power-object transpose @lambda_r : Z -> P(X)@ for a
relation @relR@ on @X x Z@:
@relLam(z, phi) := (eqZ(z, z) /\ domP(phi)) /\ (forall x. relR(x, z) <=> phi(x))@.
-}
type TriLamSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (x :: Type) (z :: Type) ->
    (x -> Type) ->
    (z -> Type) ->
    TPred prop (TriPair z z) ->
    TPred prop (TPred prop x) ->
    TPred prop (TriPair x (TPred prop x)) ->
    TPred prop (TriPair x z) ->
    TPred prop (TriPair z (TPred prop x)) ->
    TPred prop (TriPair z (TPred prop x)) ->
    TPred prop (TriPair z (TPred prop x)) ->
    TPred prop (TriTriple x z (TPred prop x)) ->
    TPred prop (TriTriple x z (TPred prop x)) ->
    TPred prop (TriTriple x z (TPred prop x)) ->
    TPred prop (TriTriple x z (TPred prop x)) ->
    TPred prop (TriTriple x z (TPred prop x)) ->
    TPred prop (TriPair z (TPred prop x)) ->
    TPred prop (TriPair z (TPred prop x)) ->
    Type
data TriLamSpec prop meetR impR reidxR allR x z okX okZ eqZ domP evTr relR eqZZ dom2 eqDom r12 ev13 imp12 imp21 iffR allLam relLam where
    MkTriLamSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (x :: Type)
            (z :: Type)
            (okX :: x -> Type)
            (okZ :: z -> Type)
            (eqZ :: TPred prop (TriPair z z))
            (domP :: TPred prop (TPred prop x))
            (evTr :: TPred prop (TriPair x (TPred prop x)))
            (relR :: TPred prop (TriPair x z))
            (eqZZ :: TPred prop (TriPair z (TPred prop x)))
            (dom2 :: TPred prop (TriPair z (TPred prop x)))
            (eqDom :: TPred prop (TriPair z (TPred prop x)))
            (r12 :: TPred prop (TriTriple x z (TPred prop x)))
            (ev13 :: TPred prop (TriTriple x z (TPred prop x)))
            (imp12 :: TPred prop (TriTriple x z (TPred prop x)))
            (imp21 :: TPred prop (TriTriple x z (TPred prop x)))
            (iffR :: TPred prop (TriTriple x z (TPred prop x)))
            (allLam :: TPred prop (TriPair z (TPred prop x)))
            (relLam :: TPred prop (TriPair z (TPred prop x))).
        reidxR (TriPair z (TPred prop x)) (TriPair z z) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (PairOk z z okZ okZ) (DiagFstRel z (TPred prop x)) eqZ eqZZ ->
        reidxR (TriPair z (TPred prop x)) (TPred prop x) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (AllOk (TPred prop x)) (SndRel z (TPred prop x)) domP dom2 ->
        meetR (TriPair z (TPred prop x)) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) eqZZ dom2 eqDom ->
        reidxR (TriTriple x z (TPred prop x)) (TriPair x z) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk x z okX okZ) (Proj12Rel x z (TPred prop x)) relR r12 ->
        reidxR (TriTriple x z (TPred prop x)) (TriPair x (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) (Proj13Rel x z (TPred prop x)) evTr ev13 ->
        TriIffSpec prop meetR impR (TriTriple x z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) r12 ev13 imp12 imp21 iffR ->
        allR (TriTriple x z (TPred prop x)) (TriPair z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) iffR allLam ->
        meetR (TriPair z (TPred prop x)) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) eqDom allLam relLam ->
        TriLamSpec prop meetR impR reidxR allR x z okX okZ eqZ domP evTr relR eqZZ dom2 eqDom r12 ev13 imp12 imp21 iffR allLam relLam

-- | Rank-2 CPS builder for 'TriLamSpec'.
withTriLam ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {z :: Type}
        {okX :: x -> Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {domP :: TPred prop (TPred prop x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {relR :: TPred prop (TriPair x z)}
        {ans :: Type}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    ( forall
        (eqZZ :: TPred prop (TriPair z (TPred prop x)))
        (dom2 :: TPred prop (TriPair z (TPred prop x)))
        (eqDom :: TPred prop (TriPair z (TPred prop x)))
        (r12 :: TPred prop (TriTriple x z (TPred prop x)))
        (ev13 :: TPred prop (TriTriple x z (TPred prop x)))
        (imp12 :: TPred prop (TriTriple x z (TPred prop x)))
        (imp21 :: TPred prop (TriTriple x z (TPred prop x)))
        (iffR :: TPred prop (TriTriple x z (TPred prop x)))
        (allLam :: TPred prop (TriPair z (TPred prop x)))
        (relLam :: TPred prop (TriPair z (TPred prop x))).
      TriLamSpec prop meetR impR reidxR allR x z okX okZ eqZ domP evTr relR eqZZ dom2 eqDom r12 ev13 imp12 imp21 iffR allLam relLam ->
      ans
    ) ->
    ans
withTriLam tp k =
    let hpZP = trFiber tp @(TriPair z (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x)))
        dfZP = diagFstSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        sndZP = sndSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        p12XZP = proj12SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p13XZP = proj13SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p23XZP = proj23SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
     in case (trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair z z) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk z z okZ okZ) @(DiagFstRel z (TPred prop x)) @eqZ dfZP, trReidxTot tp @(TriPair z (TPred prop x)) @(TPred prop x) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(AllOk (TPred prop x)) @(SndRel z (TPred prop x)) @domP sndZP, trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriPair x z) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk x z okX okZ) @(Proj12Rel x z (TPred prop x)) @relR p12XZP, trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriPair x (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(Proj13Rel x z (TPred prop x)) @evTr p13XZP) of
            (MkSomeTriposPred @eqZZ rEqZZ, MkSomeTriposPred @dom2 rDom2, MkSomeTriposPred @r12 rR12, MkSomeTriposPred @ev13 rEv13) ->
                case (hpMeet hpZP (allOk @eqZZ) (allOk @dom2), triIffTot tp @(TriTriple x z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @r12 @ev13) of
                    (MkSomeMeet @eqDom _ mrEqDom _, MkSome3 @_ @_ @iffR iffSp) ->
                        case trForallTot tp @(TriTriple x z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel x z (TPred prop x)) @iffR p23XZP of
                            MkSomeTriposPred @allLam aAllLam ->
                                case hpMeet hpZP (allOk @eqDom) (allOk @allLam) of
                                    MkSomeMeet _ mrLam _ ->
                                        k (MkTriLamSpec rEqZZ rDom2 mrEqDom rR12 rEv13 iffSp aAllLam mrLam)

-- | Auxiliary map @(x, z, p) |-> (x, p, p)@ for 'triLamMor' right strictness.
data XZPDupRel (x :: Type) (z :: Type) (p :: Type) (a :: TriTriple x z p) (b :: TriTriple x p p) where
    MkXZPDupRel :: forall {x :: Type} {z :: Type} {p :: Type} {vx :: x} {vz :: z} {vp :: p}. XZPDupRel x z p (MkTriTriple vx vz vp) (MkTriTriple vx vp vp)

-- | Auxiliary map @(x1, x2, z) |-> (x1, x2, c z)@ for 'triLamMor' totality.
data TripCurryRel (x :: Type) (z :: Type) (p :: Type) (c :: z -> p -> Type) (a :: TriTriple x x z) (b :: TriTriple x x p) where
    MkTripCurryRel ::
        forall {x :: Type} {z :: Type} {p :: Type} {c :: z -> p -> Type} {x1 :: x} {x2 :: x} {vz :: z} {vp :: p}.
        c vz vp ->
        TripCurryRel x z p c (MkTriTriple x1 x2 vz) (MkTriTriple x1 x2 vp)

-- | Auxiliary map @(x, z) |-> (x, z, c z)@ for 'triLamMor' totality.
data PairSecCurryRel (x :: Type) (z :: Type) (p :: Type) (c :: z -> p -> Type) (a :: TriPair x z) (b :: TriTriple x z p) where
    MkPairSecCurryRel ::
        forall {x :: Type} {z :: Type} {p :: Type} {c :: z -> p -> Type} {vx :: x} {vz :: z} {vp :: p}.
        c vz vp ->
        PairSecCurryRel x z p c (MkTriPair vx vz) (MkTriTriple vx vz vp)

-- | Auxiliary projection @(x, z1, z2, p) |-> (x, z1, z2)@ is 'Q123Rel'; @(x, z1, z2, p) |-> (z1, z2, p)@ is 'Q234Rel'.

{- | Power-object transpose morphism @lambda_r : Z -> P(X)@ for any strict,
extensional relation @relR@ on @X x Z@.
-}
triLamMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (a :: Type) (b :: Type) -> TPred prop (TriPair a b) -> b -> TPred prop a -> Type}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {relR :: TPred prop (TriPair x z)}
        {eqZZ :: TPred prop (TriPair z (TPred prop x))}
        {dom2' :: TPred prop (TriPair z (TPred prop x))}
        {eqDom :: TPred prop (TriPair z (TPred prop x))}
        {r12 :: TPred prop (TriTriple x z (TPred prop x))}
        {ev13' :: TPred prop (TriTriple x z (TPred prop x))}
        {imp12 :: TPred prop (TriTriple x z (TPred prop x))}
        {imp21 :: TPred prop (TriTriple x z (TPred prop x))}
        {iffR :: TPred prop (TriTriple x z (TPred prop x))}
        {allLam :: TPred prop (TriPair z (TPred prop x))}
        {relLam :: TPred prop (TriPair z (TPred prop x))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR z okZ eqZ ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriLamSpec prop meetR impR reidxR allR x z okX okZ eqZ domP evTr relR eqZZ dom2' eqDom r12 ev13' imp12 imp21 iffR allLam relLam ->
    -- | Strictness of @relR@ in @x@: @relR(x, z) |- eqX(x, x)@.
    ( forall (dfX :: TPred prop (TriPair x z)).
      reidxR (TriPair x z) (TriPair x x) (PairOk x z okX okZ) (PairOk x x okX okX) (DiagFstRel x z) eqX dfX ->
      ent (TriPair x z) (PairOk x z okX okZ) relR dfX
    ) ->
    -- | Extensionality of @relR@ in @x@: @eqX(x1, x2) /\ relR(x1, z) |- relR(x2, z)@.
    ( forall (x12 :: TPred prop (TriTriple x x z)) (rx1 :: TPred prop (TriTriple x x z)) (rx2 :: TPred prop (TriTriple x x z)) (mx :: TPred prop (TriTriple x x z)).
      reidxR (TriTriple x x z) (TriPair x x) (TripleOk x x z okX okX okZ) (PairOk x x okX okX) (Proj12Rel x x z) eqX x12 ->
      reidxR (TriTriple x x z) (TriPair x z) (TripleOk x x z okX okX okZ) (PairOk x z okX okZ) (Proj13Rel x x z) relR rx1 ->
      reidxR (TriTriple x x z) (TriPair x z) (TripleOk x x z okX okX okZ) (PairOk x z okX okZ) (Proj23Rel x x z) relR rx2 ->
      meetR (TriTriple x x z) (TripleOk x x z okX okX okZ) x12 rx1 mx ->
      ent (TriTriple x x z) (TripleOk x x z okX okX okZ) mx rx2
    ) ->
    -- | Extensionality of @relR@ in @z@: @relR(x, z1) /\ eqZ(z1, z2) |- relR(x, z2)@.
    ( forall (rz1 :: TPred prop (TriTriple x z z)) (z23 :: TPred prop (TriTriple x z z)) (rz2 :: TPred prop (TriTriple x z z)) (mz :: TPred prop (TriTriple x z z)).
      reidxR (TriTriple x z z) (TriPair x z) (TripleOk x z z okX okZ okZ) (PairOk x z okX okZ) (Proj12Rel x z z) relR rz1 ->
      reidxR (TriTriple x z z) (TriPair z z) (TripleOk x z z okX okZ okZ) (PairOk z z okZ okZ) (Proj23Rel x z z) eqZ z23 ->
      reidxR (TriTriple x z z) (TriPair x z) (TripleOk x z z okX okZ okZ) (PairOk x z okX okZ) (Proj13Rel x z z) relR rz2 ->
      meetR (TriTriple x z z) (TripleOk x z z okX okZ okZ) rz1 z23 mz ->
      ent (TriTriple x z z) (TripleOk x z z okX okZ okZ) mz rz2
    ) ->
    TriMor prop ent meetR reidxR exR z okZ eqZ (TPred prop x) (AllOk (TPred prop x)) eqPow relLam
triLamMor tp pc _ objZ powSp@(MkTriPowEqSpec rEvTr (MkTriPowStrictSpec rPowEqXX irStrict aStrict) (MkTriPowExtSpec rPowEq12 rPowEv13 rPowEv23 mrPowEqEv irExt aExt) mrDom rPE12 rPE13 iffP aAllIff rDom1 rDom2 mrDom12 mrEqPow) (MkTriLamSpec rEqZZ rDom2' mrEqDom rR12 rEv13' iffR aAllLam mrLam) strictRX extRX extRZ =
    let objP = triPowObj tp powSp
        hpZ = trFiber tp @z @okZ
        hpXZ = trFiber tp @(TriPair x z) @(PairOk x z okX okZ)
        hpXXZ = trFiber tp @(TriTriple x x z) @(TripleOk x x z okX okX okZ)
        hpXZZ = trFiber tp @(TriTriple x z z) @(TripleOk x z z okX okZ okZ)
        hpZP = trFiber tp @(TriPair z (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x)))
        hpXZP = trFiber tp @(TriTriple x z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x)))
        hpZZP = trFiber tp @(TriTriple z z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x)))
        hpZPP = trFiber tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        hpQzzp = trFiber tp @(TriQuad x z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x)))
        hpQzpp = trFiber tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        dfZP = diagFstSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        dsZP = diagSndSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        fstZP = fstSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        sndZP = sndSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        fstPP = fstSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        sndPP = sndSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        dsZZ = diagSndSetFun @z @z @okZ @okZ
        p12XPP = proj12SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13XPP = proj13SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23XPP = proj23SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p12XZP = proj12SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p13XZP = proj13SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p23XZP = proj23SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p12ZZP = proj12SetFun @z @z @(TPred prop x) @okZ @okZ @(AllOk (TPred prop x))
        p13ZZP = proj13SetFun @z @z @(TPred prop x) @okZ @okZ @(AllOk (TPred prop x))
        p23ZZP = proj23SetFun @z @z @(TPred prop x) @okZ @okZ @(AllOk (TPred prop x))
        p12ZPP = proj12SetFun @z @(TPred prop x) @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23ZPP = proj23SetFun @z @(TPred prop x) @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13ZPP = proj13SetFun @z @(TPred prop x) @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
     in MkTriMor
            { tmDom = objZ
            , tmCod = objP
            , tmStrictL = \rDf -> hpTrans hpZP (triMeetL tp mrLam) (hpTrans hpZP (triMeetL tp mrEqDom) (preFwd (triposReidxUnique tp dfZP rEqZZ rDf)))
            , tmStrictR = \rDs ->
                let dZP :: SetFun (TriTriple x z (TPred prop x)) (TriTriple x (TPred prop x) (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (XZPDupRel x z (TPred prop x))
                    dZP = MkSetFun (\(MkTripleOk ox _ _) -> MkSomeRelOut (MkTripleOk ox MkAllOk MkAllOk) MkXZPDupRel) (\_ MkXZPDupRel MkXZPDupRel -> Refl) (\(MkTripleOk ox _ _) MkXZPDupRel -> MkTripleOk ox MkAllOk MkAllOk)
                    pbDs :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriPair z (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriTriple x z (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (DiagSndRel z (TPred prop x)) (XZPDupRel x z (TPred prop x)) (Proj23Rel x z (TPred prop x))
                    pbDs =
                        MkSetPullback
                            { spF = p23XPP
                            , spG = dsZP
                            , spP1 = dZP
                            , spP2 = p23XZP
                            , spComm = \_ MkXZPDupRel MkProj23Rel MkProj23Rel MkDiagSndRel -> Refl
                            , spFill = \(MkTripleOk ox _ _) (MkPairOk oz _) MkProj23Rel MkDiagSndRel -> MkSomePbWitness (MkTripleOk ox oz MkAllOk) MkXZPDupRel MkProj23Rel
                            }
                 in case (trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @dom12 dsZP, trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @allIff dsZP, trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @dom1 dsZP, trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @dom2 dsZP) of
                        (MkSomeTriposPred @dsD12 rDsD12, MkSomeTriposPred @dsAll rDsAll, MkSomeTriposPred @dsD1 rDsD1, MkSomeTriposPred @dsD2 rDsD2) ->
                            case (hpMeet hpZP (allOk @dsD12) (allOk @dsAll), hpMeet hpZP (allOk @dsD1) (allOk @dsD2), trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(XZPDupRel x z (TPred prop x)) @pIff dZP, trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(XZPDupRel x z (TPred prop x)) @pe12 dZP, trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(XZPDupRel x z (TPred prop x)) @pe13 dZP) of
                                (MkSomeMeet _ mrDs _, MkSomeMeet _ mrDsD _, MkSomeTriposPred @dIff rDIff, MkSomeTriposPred @de1 rDE1, MkSomeTriposPred @de2 rDE2) ->
                                    case (trForallTot tp @(TriTriple x z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel x z (TPred prop x)) @dIff p23XZP, trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel x z (TPred prop x)) @relLam p23XZP, triIffTot tp @(TriTriple x z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @de1 @de2) of
                                        (MkSomeTriposPred aDsAll, MkSomeTriposPred @p23Lam rP23Lam, MkSome3 iffD) ->
                                            case (hpMeet hpXZP (allOk @p23Lam) (allOk @de1), hpMeet hpXZP (allOk @p23Lam) (allOk @de2)) of
                                                (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                                    let toD = hpTrans hpZP (triMeetL tp mrLam) (triMeetR tp mrEqDom)
                                                        toDsD1 = hpTrans hpZP toD (preFwd (triReidxCompExt tp dsZP fstPP sndZP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rDom1 rDsD1 rDom2'))
                                                        toDsD2 = hpTrans hpZP toD (preFwd (triReidxCompExt tp dsZP sndPP sndZP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkSndRel) (\_ (MkTriCompRel MkDiagSndRel MkSndRel) -> MkSndRel)) rDom2 rDsD2 rDom2'))
                                                        toDsD12 = hpTrans hpZP (triMeetIntro tp mrDsD toDsD1 toDsD2) (preBwd (triReidxMeetEq tp dsZP mrDom12 rDsD1 rDsD2 rDsD12 mrDsD))
                                                        e1 = triReidxCompExt tp dZP p12XPP p13XZP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkXZPDupRel MkProj12Rel) (\_ (MkTriCompRel MkXZPDupRel MkProj12Rel) -> MkProj13Rel)) rPE12 rDE1 rEv13'
                                                        e2 = triReidxCompExt tp dZP p13XPP p13XZP (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkXZPDupRel MkProj13Rel) (\_ (MkTriCompRel MkXZPDupRel MkProj13Rel) -> MkProj13Rel)) rPE13 rDE2 rEv13'
                                                        toDIff = hpTrans hpXZP (triIffIntro tp iffD m1 (hpTrans hpXZP (triMeetR tp m1) (hpTrans hpXZP (preBwd e1) (preFwd e2))) m2 (hpTrans hpXZP (triMeetR tp m2) (hpTrans hpXZP (preBwd e2) (preFwd e1)))) (preBwd (triIffReidx tp dZP iffP rDE1 rDE2 rDIff iffD))
                                                        toDsAll = hpTrans hpZP (trForallAdjBwd tp p23XZP aDsAll rP23Lam toDIff) (preBwd (trBCForall tp pbDs rDIff aDsAll aAllIff rDsAll))
                                                     in hpTrans hpZP (triMeetIntro tp mrDs toDsD12 toDsAll) (preBwd (triReidxMeetEq tp dsZP mrEqPow rDsD12 rDsAll rDs mrDs))
            , tmExtL = \rZ12 rL13 rL23 mr ->
                -- eqZ(z1, z2) /\ relLam(z1, p) |- relLam(z2, p)
                let q123 = q123SetFun @x @z @z @(TPred prop x) @okX @okZ @okZ @(AllOk (TPred prop x))
                    q124 = q124SetFun @x @z @z @(TPred prop x) @okX @okZ @okZ @(AllOk (TPred prop x))
                    q134 = q134SetFun @x @z @z @(TPred prop x) @okX @okZ @okZ @(AllOk (TPred prop x))
                    q234 = q234SetFun @x @z @z @(TPred prop x) @okX @okZ @okZ @(AllOk (TPred prop x))
                    p12XZZ = proj12SetFun @x @z @z @okX @okZ @okZ
                    p23XZZ = proj23SetFun @x @z @z @okX @okZ @okZ
                    p13XZZ = proj13SetFun @x @z @z @okX @okZ @okZ
                    sw23XZZ = swap23SetFun @x @z @z @okX @okZ @okZ
                    swZZ = swapSetFun @z @z @okZ @okZ
                    pbL1 :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple z z (TPred prop x)) (TriPair z (TPred prop x)) (TriQuad x z z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) (Proj13Rel z z (TPred prop x)) (Q124Rel x z z (TPred prop x)) (Q234Rel x z z (TPred prop x))
                    pbL1 =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = p13ZZP
                            , spP1 = q124
                            , spP2 = q234
                            , spComm = \_ MkQ124Rel MkQ234Rel MkProj23Rel MkProj13Rel -> Refl
                            , spFill = \(MkTripleOk ox oz1 _) (MkTripleOk _ oz2 _) MkProj23Rel MkProj13Rel -> MkSomePbWitness (MkQuadOk ox oz1 oz2 MkAllOk) MkQ124Rel MkQ234Rel
                            }
                    pbL2 :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple z z (TPred prop x)) (TriPair z (TPred prop x)) (TriQuad x z z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) (Proj23Rel z z (TPred prop x)) (Q134Rel x z z (TPred prop x)) (Q234Rel x z z (TPred prop x))
                    pbL2 =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = p23ZZP
                            , spP1 = q134
                            , spP2 = q234
                            , spComm = \_ MkQ134Rel MkQ234Rel MkProj23Rel MkProj23Rel -> Refl
                            , spFill = \(MkTripleOk ox oz2 _) (MkTripleOk oz1 _ _) MkProj23Rel MkProj23Rel -> MkSomePbWitness (MkQuadOk ox oz1 oz2 MkAllOk) MkQ134Rel MkQ234Rel
                            }
                 in case (trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z z (TPred prop x)) @eqDom p13ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z z (TPred prop x)) @allLam p13ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel z z (TPred prop x)) @eqDom p23ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel z z (TPred prop x)) @allLam p23ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z z (TPred prop x)) @eqZZ p13ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z z (TPred prop x)) @dom2' p13ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel z z (TPred prop x)) @eqZZ p23ZZP, trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel z z (TPred prop x)) @dom2' p23ZZP) of
                        (MkSomeTriposPred @ed13 rED13, MkSomeTriposPred @al13 rAL13, MkSomeTriposPred @ed23 rED23, MkSomeTriposPred @al23 rAL23, MkSomeTriposPred @ez13 rEZ13, MkSomeTriposPred @dm13 rDM13, MkSomeTriposPred @ez23 rEZ23, MkSomeTriposPred @dm23 rDM23) ->
                            case (hpMeet hpZZP (allOk @ed13) (allOk @al13), hpMeet hpZZP (allOk @ed23) (allOk @al23), hpMeet hpZZP (allOk @ez13) (allOk @dm13), hpMeet hpZZP (allOk @ez23) (allOk @dm23), trReidxTot tp @(TriPair z z) @(TriPair z z) @(PairOk z z okZ okZ) @(PairOk z z okZ okZ) @(DiagSndRel z z) @eqZ dsZZ, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z z (TPred prop x)) @iffR q124, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q134Rel x z z (TPred prop x)) @iffR q134) of
                                (MkSomeMeet _ mr13 _, MkSomeMeet _ mr23 _, MkSomeMeet _ mrED13 _, MkSomeMeet _ mrED23 _, MkSomeTriposPred @dsZ rDsZ, MkSomeTriposPred @qi1 rQI1, MkSomeTriposPred @qi2 rQI2) ->
                                    case (trReidxTot tp @(TriTriple z z (TPred prop x)) @(TriPair z z) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(PairOk z z okZ okZ) @(Proj12Rel z z (TPred prop x)) @dsZ p12ZZP, trForallTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(Q234Rel x z z (TPred prop x)) @qi1 q234, trForallTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(Q234Rel x z z (TPred prop x)) @qi2 q234, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(Q234Rel x z z (TPred prop x)) @_ q234) of
                                        (MkSomeTriposPred rP12Ds, MkSomeTriposPred @allQ1 aQ1, MkSomeTriposPred aQ2, MkSomeTriposPred @qM rQM) ->
                                            case (trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(Q234Rel x z z (TPred prop x)) @allQ1 q234, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z z (TPred prop x)) @r12 q124, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z z (TPred prop x)) @ev13' q124, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q134Rel x z z (TPred prop x)) @r12 q134, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q134Rel x z z (TPred prop x)) @ev13' q134) of
                                                (MkSomeTriposPred rQA1, MkSomeTriposPred @qr1 rQR1, MkSomeTriposPred @qe1 rQE1, MkSomeTriposPred @qr2 rQR2, MkSomeTriposPred @qe2 rQE2) ->
                                                    case (triIffTot tp @(TriQuad x z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @qr1 @qe1, triIffTot tp @(TriQuad x z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @qr2 @qe2, trReidxTot tp @(TriTriple x z z) @(TriPair x z) @(TripleOk x z z okX okZ okZ) @(PairOk x z okX okZ) @(Proj12Rel x z z) @relR p12XZZ, trReidxTot tp @(TriTriple x z z) @(TriPair z z) @(TripleOk x z z okX okZ okZ) @(PairOk z z okZ okZ) @(Proj23Rel x z z) @eqZ p23XZZ, trReidxTot tp @(TriTriple x z z) @(TriPair x z) @(TripleOk x z z okX okZ okZ) @(PairOk x z okX okZ) @(Proj13Rel x z z) @relR p13XZZ) of
                                                        (MkSome3 iffQ1, MkSome3 iffQ2, MkSomeTriposPred @xz1 rXZ1, MkSomeTriposPred @xzE rXZE, MkSomeTriposPred @xz2 rXZ2) ->
                                                            case (hpMeet hpXZZ (allOk @xz1) (allOk @xzE), trReidxTot tp @(TriPair z z) @(TriPair z z) @(PairOk z z okZ okZ) @(PairOk z z okZ okZ) @(SwapRel z z) @eqZ swZZ) of
                                                                (MkSomeMeet @mXZZ _ mrXZZ _, MkSomeTriposPred @swZ rSwZ) ->
                                                                    case (trReidxTot tp @(TriTriple x z z) @(TriTriple x z z) @(TripleOk x z z okX okZ okZ) @(TripleOk x z z okX okZ okZ) @(Swap23Rel x z z) @xz1 sw23XZZ, trReidxTot tp @(TriTriple x z z) @(TriTriple x z z) @(TripleOk x z z okX okZ okZ) @(TripleOk x z z okX okZ okZ) @(Swap23Rel x z z) @xzE sw23XZZ, trReidxTot tp @(TriTriple x z z) @(TriTriple x z z) @(TripleOk x z z okX okZ okZ) @(TripleOk x z z okX okZ okZ) @(Swap23Rel x z z) @xz2 sw23XZZ, trReidxTot tp @(TriTriple x z z) @(TriTriple x z z) @(TripleOk x z z okX okZ okZ) @(TripleOk x z z okX okZ okZ) @(Swap23Rel x z z) @mXZZ sw23XZZ, trReidxTot tp @(TriTriple x z z) @(TriPair z z) @(TripleOk x z z okX okZ okZ) @(PairOk z z okZ okZ) @(Proj23Rel x z z) @swZ p23XZZ) of
                                                                        (MkSomeTriposPred @s1 rS1, MkSomeTriposPred @sE rSE, MkSomeTriposPred rS2, MkSomeTriposPred rSM, MkSomeTriposPred rP23SwZ) ->
                                                                            case (hpMeet hpXZZ (allOk @s1) (allOk @sE), hpMeet hpXZZ (allOk @xz2) (allOk @xzE)) of
                                                                                (MkSomeMeet _ mrSwM _, MkSomeMeet @mXZZ2 _ mrXZZ2 _) ->
                                                                                    case (trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z z) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z z okX okZ okZ) @(Q123Rel x z z (TPred prop x)) @xz1 q123, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z z) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z z okX okZ okZ) @(Q123Rel x z z (TPred prop x)) @xzE q123, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z z) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z z okX okZ okZ) @(Q123Rel x z z (TPred prop x)) @xz2 q123, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z z) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z z okX okZ okZ) @(Q123Rel x z z (TPred prop x)) @mXZZ q123, trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple x z z) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk x z z okX okZ okZ) @(Q123Rel x z z (TPred prop x)) @mXZZ2 q123) of
                                                                                        (MkSomeTriposPred @qx1 rQX1, MkSomeTriposPred @qxE rQXE, MkSomeTriposPred @qx2 rQX2, MkSomeTriposPred rQMX1, MkSomeTriposPred rQMX2) ->
                                                                                            case (hpMeet hpQzzp (allOk @qx1) (allOk @qxE), hpMeet hpQzzp (allOk @qx2) (allOk @qxE), hpMeet hpQzzp (allOk @qM) (allOk @qr2), hpMeet hpQzzp (allOk @qM) (allOk @qe2), trReidxTot tp @(TriQuad x z z (TPred prop x)) @(TriTriple z z (TPred prop x)) @(QuadOk x z z (TPred prop x) okX okZ okZ (AllOk (TPred prop x))) @(TripleOk z z (TPred prop x) okZ okZ (AllOk (TPred prop x))) @(Q234Rel x z z (TPred prop x)) @_ q234) of
                                                                                                (MkSomeMeet _ mrQX1 _, MkSomeMeet _ mrQX2 _, MkSomeMeet _ mFwd _, MkSomeMeet _ mBwd _, MkSomeTriposPred rQZ12) ->
                                                                                                    let sp13 = hpTrans hpZZP (triMeetR tp mr) (preFwd (triReidxMeetEq tp p13ZZP mrLam rED13 rAL13 rL13 mr13))
                                                                                                        toEZ23 = hpTrans hpZZP (triMeetL tp mr) (hpTrans hpZZP (trReidxMono tp p12ZZP rZ12 rP12Ds (toStrictR tp objZ rDsZ)) (preFwd (triReidxSquare tp p12ZZP dsZZ p23ZZP dfZP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagSndRel) -> MkTriCompRel MkProj23Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj23Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagSndRel)) rDsZ rP12Ds rEqZZ rEZ23)))
                                                                                                        toDM23 = hpTrans hpZZP sp13 (hpTrans hpZZP (triMeetL tp mr13) (hpTrans hpZZP (preFwd (triReidxMeetEq tp p13ZZP mrEqDom rEZ13 rDM13 rED13 mrED13)) (hpTrans hpZZP (triMeetR tp mrED13) (preFwd (triReidxSquare tp p13ZZP sndZP p23ZZP sndZP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rDom2' rDM13 rDom2' rDM23)))))
                                                                                                        toED23 = hpTrans hpZZP (triMeetIntro tp mrED23 toEZ23 toDM23) (preBwd (triReidxMeetEq tp p23ZZP mrEqDom rEZ23 rDM23 rED23 mrED23))
                                                                                                        -- Symmetrized extRZ: relR(x, z2) /\ eqZ(z1, z2) |- relR(x, z1)
                                                                                                        extRZBwd =
                                                                                                            let toS1 = hpTrans hpXZZ (triMeetL tp mrXZZ2) (preFwd (triReidxCompExt tp sw23XZZ p12XZZ p13XZZ (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap23Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj12Rel) -> MkProj13Rel)) rXZ1 rS1 rXZ2))
                                                                                                                toSE = hpTrans hpXZZ (triMeetR tp mrXZZ2) (hpTrans hpXZZ (trReidxMono tp p23XZZ rXZE rP23SwZ (toSym objZ rSwZ)) (preFwd (triReidxSquare tp p23XZZ swZZ sw23XZZ p23XZZ (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSwapRel) -> MkTriCompRel MkSwap23Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkSwapRel)) rSwZ rP23SwZ rXZE rSE)))
                                                                                                             in hpTrans hpXZZ (hpTrans hpXZZ (triMeetIntro tp mrSwM toS1 toSE) (preBwd (triReidxMeetEq tp sw23XZZ mrXZZ rS1 rSE rSM mrSwM))) (hpTrans hpXZZ (trReidxMono tp sw23XZZ rSM rS2 (extRZ rXZ1 rXZE rXZ2 mrXZZ)) (preBwd (triReidxCompExt tp sw23XZZ p13XZZ p12XZZ (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj12Rel -> MkTriCompRel MkSwap23Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap23Rel MkProj13Rel) -> MkProj12Rel)) rXZ2 rS2 rXZ1)))
                                                                                                        toQIff1 = hpTrans hpQzzp (trReidxMono tp q234 rQM rQA1 (hpTrans hpZZP sp13 (hpTrans hpZZP (triMeetR tp mr13) (preFwd (trBCForall tp pbL1 rQI1 aQ1 aAllLam rAL13))))) (hpTrans hpQzzp (trForallAdjFwd tp q234 aQ1 rQA1 (hpRefl hpZZP (allOk @allQ1))) (preFwd (triIffReidx tp q124 iffR rQR1 rQE1 rQI1 iffQ1)))
                                                                                                        toQXE = hpTrans hpQzzp (trReidxMono tp q234 rQM rQZ12 (triMeetL tp mr)) (preFwd (triReidxSquare tp q234 p12ZZP q123 p23XZZ (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel)) rZ12 rQZ12 rXZE rQXE))
                                                                                                        eR1 = triReidxSquare tp q124 p12XZP q123 p12XZZ (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkTriCompRel MkQ124Rel MkProj12Rel)) rR12 rQR1 rXZ1 rQX1
                                                                                                        eR2 = triReidxSquare tp q134 p12XZP q123 p13XZZ (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel)) rR12 rQR2 rXZ2 rQX2
                                                                                                        eEv = triReidxSquare tp q124 p13XZP q134 p13XZP (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel)) rEv13' rQE1 rEv13' rQE2
                                                                                                        fwd = hpTrans hpQzzp (triIffElimL tp iffQ1 (hpTrans hpQzzp (triMeetL tp mFwd) toQIff1) (hpTrans hpQzzp (hpTrans hpQzzp (triMeetIntro tp mrQX2 (hpTrans hpQzzp (triMeetR tp mFwd) (preFwd eR2)) (hpTrans hpQzzp (triMeetL tp mFwd) toQXE)) (preBwd (triReidxMeetEq tp q123 mrXZZ2 rQX2 rQXE rQMX2 mrQX2))) (hpTrans hpQzzp (trReidxMono tp q123 rQMX2 rQX1 extRZBwd) (preBwd eR1)))) (preFwd eEv)
                                                                                                        bwd = hpTrans hpQzzp (hpTrans hpQzzp (triMeetIntro tp mrQX1 (hpTrans hpQzzp (triIffElimR tp iffQ1 (hpTrans hpQzzp (triMeetL tp mBwd) toQIff1) (hpTrans hpQzzp (triMeetR tp mBwd) (preBwd eEv))) (preFwd eR1)) (hpTrans hpQzzp (triMeetL tp mBwd) toQXE)) (preBwd (triReidxMeetEq tp q123 mrXZZ rQX1 rQXE rQMX1 mrQX1))) (hpTrans hpQzzp (trReidxMono tp q123 rQMX1 rQX2 (extRZ rXZ1 rXZE rXZ2 mrXZZ)) (preBwd eR2))
                                                                                                        toAL23 = hpTrans hpZZP (trForallAdjBwd tp q234 aQ2 rQM (hpTrans hpQzzp (triIffIntro tp iffQ2 mFwd fwd mBwd bwd) (preBwd (triIffReidx tp q134 iffR rQR2 rQE2 rQI2 iffQ2)))) (preBwd (trBCForall tp pbL2 rQI2 aQ2 aAllLam rAL23))
                                                                                                     in hpTrans hpZZP (triMeetIntro tp mr23 toED23 toAL23) (preBwd (triReidxMeetEq tp p23ZZP mrLam rED23 rAL23 rL23 mr23))
            , tmExtR = \rL12 rP23 rL13 mr ->
                -- relLam(z, p1) /\ eqPow(p1, p2) |- relLam(z, p2)
                let q123 = q123SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    q134 = q134SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    q124 = q124SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    q234 = q234SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    pbR1 :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple z (TPred prop x) (TPred prop x)) (TriPair z (TPred prop x)) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) (Proj12Rel z (TPred prop x) (TPred prop x)) (Q123Rel x z (TPred prop x) (TPred prop x)) (Q234Rel x z (TPred prop x) (TPred prop x))
                    pbR1 =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = p12ZPP
                            , spP1 = q123
                            , spP2 = q234
                            , spComm = \_ MkQ123Rel MkQ234Rel MkProj23Rel MkProj12Rel -> Refl
                            , spFill = \(MkTripleOk ox oz _) (MkTripleOk _ _ _) MkProj23Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ123Rel MkQ234Rel
                            }
                    pbR2 :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriTriple z (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (Proj23Rel z (TPred prop x) (TPred prop x)) (Q134Rel x z (TPred prop x) (TPred prop x)) (Q234Rel x z (TPred prop x) (TPred prop x))
                    pbR2 =
                        MkSetPullback
                            { spF = p23XPP
                            , spG = p23ZPP
                            , spP1 = q134
                            , spP2 = q234
                            , spComm = \_ MkQ134Rel MkQ234Rel MkProj23Rel MkProj23Rel -> Refl
                            , spFill = \(MkTripleOk ox _ _) (MkTripleOk oz _ _) MkProj23Rel MkProj23Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ134Rel MkQ234Rel
                            }
                    pbR3 :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple z (TPred prop x) (TPred prop x)) (TriPair z (TPred prop x)) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) (Proj13Rel z (TPred prop x) (TPred prop x)) (Q124Rel x z (TPred prop x) (TPred prop x)) (Q234Rel x z (TPred prop x) (TPred prop x))
                    pbR3 =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = p13ZPP
                            , spP1 = q124
                            , spP2 = q234
                            , spComm = \_ MkQ124Rel MkQ234Rel MkProj23Rel MkProj13Rel -> Refl
                            , spFill = \(MkTripleOk ox oz _) (MkTripleOk _ _ _) MkProj23Rel MkProj13Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ124Rel MkQ234Rel
                            }
                 in case (trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @eqDom p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @allLam p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @dom12 p23ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @allIff p23ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @eqDom p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @allLam p13ZPP) of
                        (MkSomeTriposPred @ed12 rED12, MkSomeTriposPred @al12 rAL12, MkSomeTriposPred @pd23 rPD23, MkSomeTriposPred @pa23 rPA23, MkSomeTriposPred @ed13 rED13, MkSomeTriposPred @al13 rAL13) ->
                            case (hpMeet hpZPP (allOk @ed12) (allOk @al12), hpMeet hpZPP (allOk @pd23) (allOk @pa23), hpMeet hpZPP (allOk @ed13) (allOk @al13), trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @eqZZ p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @dom2' p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @dom1 p23ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @dom2 p23ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @eqZZ p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @dom2' p13ZPP) of
                                (MkSomeMeet _ mr12 _, MkSomeMeet _ mr23 _, MkSomeMeet _ mr13 _, MkSomeTriposPred @ez12 rEZ12, MkSomeTriposPred @dm12 rDM12, MkSomeTriposPred @pd1 rPD1, MkSomeTriposPred @pd2 rPD2, MkSomeTriposPred @ez13 rEZ13, MkSomeTriposPred @dm13 rDM13) ->
                                    case (hpMeet hpZPP (allOk @ez12) (allOk @dm12), hpMeet hpZPP (allOk @pd1) (allOk @pd2), hpMeet hpZPP (allOk @ez13) (allOk @dm13), trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @iffR q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pIff q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @iffR q124) of
                                        (MkSomeMeet _ mrED12 _, MkSomeMeet _ mrPD _, MkSomeMeet _ mrED13 _, MkSomeTriposPred @qi1 rQI1, MkSomeTriposPred @qi2 rQI2, MkSomeTriposPred @qi3 rQI3) ->
                                            case (trForallTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @qi1 q234, trForallTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @qi2 q234, trForallTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @qi3 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @_ q234) of
                                                (MkSomeTriposPred @allQ1 aQ1, MkSomeTriposPred @allQ2 aQ2, MkSomeTriposPred aQ3, MkSomeTriposPred @qM rQM) ->
                                                    case (trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @allQ1 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @allQ2 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @r12 q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @ev13' q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pe12 q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pe13 q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @r12 q124, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @ev13' q124) of
                                                        (MkSomeTriposPred rQA1, MkSomeTriposPred rQA2, MkSomeTriposPred @qr1 rQR1, MkSomeTriposPred @qe1 rQE1, MkSomeTriposPred @qp1 rQP1, MkSomeTriposPred @qp2 rQP2, MkSomeTriposPred @qr3 rQR3, MkSomeTriposPred @qe3 rQE3) ->
                                                            case (triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qr1 @qe1, triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qp1 @qp2, triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qr3 @qe3) of
                                                                (MkSome3 iff1, MkSome3 iff2, MkSome3 iff3) ->
                                                                    case (hpMeet hpQzpp (allOk @qM) (allOk @qr3), hpMeet hpQzpp (allOk @qM) (allOk @qe3)) of
                                                                        (MkSomeMeet _ m1 _, MkSomeMeet _ m3 _) ->
                                                                            let sp12 = hpTrans hpZPP (triMeetL tp mr) (preFwd (triReidxMeetEq tp p12ZPP mrLam rED12 rAL12 rL12 mr12))
                                                                                sp23 = hpTrans hpZPP (triMeetR tp mr) (preFwd (triReidxMeetEq tp p23ZPP mrEqPow rPD23 rPA23 rP23 mr23))
                                                                                toEZ13 = hpTrans hpZPP sp12 (hpTrans hpZPP (triMeetL tp mr12) (hpTrans hpZPP (preFwd (triReidxMeetEq tp p12ZPP mrEqDom rEZ12 rDM12 rED12 mrED12)) (hpTrans hpZPP (triMeetL tp mrED12) (preFwd (triReidxSquare tp p12ZPP dfZP p13ZPP dfZP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkDiagFstRel) -> MkTriCompRel MkProj13Rel MkDiagFstRel) (\_ (MkTriCompRel MkProj13Rel MkDiagFstRel) -> MkTriCompRel MkProj12Rel MkDiagFstRel)) rEqZZ rEZ12 rEqZZ rEZ13)))))
                                                                                toDM13 = hpTrans hpZPP sp23 (hpTrans hpZPP (triMeetL tp mr23) (hpTrans hpZPP (preFwd (triReidxMeetEq tp p23ZPP mrDom12 rPD1 rPD2 rPD23 mrPD)) (hpTrans hpZPP (triMeetR tp mrPD) (preFwd (triReidxSquare tp p23ZPP sndPP p13ZPP sndZP (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rDom2 rPD2 rDom2' rDM13)))))
                                                                                toED13 = hpTrans hpZPP (triMeetIntro tp mrED13 toEZ13 toDM13) (preBwd (triReidxMeetEq tp p13ZPP mrEqDom rEZ13 rDM13 rED13 mrED13))
                                                                                toQ1 = hpTrans hpQzpp (trReidxMono tp q234 rQM rQA1 (hpTrans hpZPP sp12 (hpTrans hpZPP (triMeetR tp mr12) (preFwd (trBCForall tp pbR1 rQI1 aQ1 aAllLam rAL12))))) (hpTrans hpQzpp (trForallAdjFwd tp q234 aQ1 rQA1 (hpRefl hpZPP (allOk @allQ1))) (preFwd (triIffReidx tp q123 iffR rQR1 rQE1 rQI1 iff1)))
                                                                                toQ2 = hpTrans hpQzpp (trReidxMono tp q234 rQM rQA2 (hpTrans hpZPP sp23 (hpTrans hpZPP (triMeetR tp mr23) (preFwd (trBCForall tp pbR2 rQI2 aQ2 aAllIff rPA23))))) (hpTrans hpQzpp (trForallAdjFwd tp q234 aQ2 rQA2 (hpRefl hpZPP (allOk @allQ2))) (preFwd (triIffReidx tp q134 iffP rQP1 rQP2 rQI2 iff2)))
                                                                                eR = triReidxSquare tp q123 p12XZP q124 p12XZP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj12Rel)) rR12 rQR1 rR12 rQR3
                                                                                e1 = triReidxSquare tp q123 p13XZP q134 p12XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel)) rEv13' rQE1 rPE12 rQP1
                                                                                e2 = triReidxSquare tp q134 p13XPP q124 p13XZP (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel) (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel)) rPE13 rQP2 rEv13' rQE3
                                                                                fwd = hpTrans hpQzpp (triIffElimL tp iff2 (hpTrans hpQzpp (triMeetL tp m1) toQ2) (hpTrans hpQzpp (triIffElimL tp iff1 (hpTrans hpQzpp (triMeetL tp m1) toQ1) (hpTrans hpQzpp (triMeetR tp m1) (preBwd eR))) (preFwd e1))) (preFwd e2)
                                                                                bwd = hpTrans hpQzpp (triIffElimR tp iff1 (hpTrans hpQzpp (triMeetL tp m3) toQ1) (hpTrans hpQzpp (triIffElimR tp iff2 (hpTrans hpQzpp (triMeetL tp m3) toQ2) (hpTrans hpQzpp (triMeetR tp m3) (preBwd e2))) (preBwd e1))) (preFwd eR)
                                                                                toAL13 = hpTrans hpZPP (trForallAdjBwd tp q234 aQ3 rQM (hpTrans hpQzpp (triIffIntro tp iff3 m1 fwd m3 bwd) (preBwd (triIffReidx tp q124 iffR rQR3 rQE3 rQI3 iff3)))) (preBwd (trBCForall tp pbR3 rQI3 aQ3 aAllLam rAL13))
                                                                             in hpTrans hpZPP (triMeetIntro tp mr13 toED13 toAL13) (preBwd (triReidxMeetEq tp p13ZPP mrLam rED13 rAL13 rL13 mr13))
            , tmSingleVal = \rL12 rL13 rP23 mr ->
                -- relLam(z, p1) /\ relLam(z, p2) |- eqPow(p1, p2)
                let q123 = q123SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    q134 = q134SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    q124 = q124SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    q234 = q234SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
                    pbS1 :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple z (TPred prop x) (TPred prop x)) (TriPair z (TPred prop x)) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) (Proj12Rel z (TPred prop x) (TPred prop x)) (Q123Rel x z (TPred prop x) (TPred prop x)) (Q234Rel x z (TPred prop x) (TPred prop x))
                    pbS1 =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = p12ZPP
                            , spP1 = q123
                            , spP2 = q234
                            , spComm = \_ MkQ123Rel MkQ234Rel MkProj23Rel MkProj12Rel -> Refl
                            , spFill = \(MkTripleOk ox oz _) (MkTripleOk _ _ _) MkProj23Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ123Rel MkQ234Rel
                            }
                    pbS2 :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple z (TPred prop x) (TPred prop x)) (TriPair z (TPred prop x)) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) (Proj13Rel z (TPred prop x) (TPred prop x)) (Q124Rel x z (TPred prop x) (TPred prop x)) (Q234Rel x z (TPred prop x) (TPred prop x))
                    pbS2 =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = p13ZPP
                            , spP1 = q124
                            , spP2 = q234
                            , spComm = \_ MkQ124Rel MkQ234Rel MkProj23Rel MkProj13Rel -> Refl
                            , spFill = \(MkTripleOk ox oz _) (MkTripleOk _ _ _) MkProj23Rel MkProj13Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ124Rel MkQ234Rel
                            }
                    pbS3 :: SetPullback (TriTriple x (TPred prop x) (TPred prop x)) (TriTriple z (TPred prop x) (TPred prop x)) (TriPair (TPred prop x) (TPred prop x)) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) (TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj23Rel x (TPred prop x) (TPred prop x)) (Proj23Rel z (TPred prop x) (TPred prop x)) (Q134Rel x z (TPred prop x) (TPred prop x)) (Q234Rel x z (TPred prop x) (TPred prop x))
                    pbS3 =
                        MkSetPullback
                            { spF = p23XPP
                            , spG = p23ZPP
                            , spP1 = q134
                            , spP2 = q234
                            , spComm = \_ MkQ134Rel MkQ234Rel MkProj23Rel MkProj23Rel -> Refl
                            , spFill = \(MkTripleOk ox _ _) (MkTripleOk oz _ _) MkProj23Rel MkProj23Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ134Rel MkQ234Rel
                            }
                 in case (trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @eqDom p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @allLam p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @eqDom p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @allLam p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @dom12 p23ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @allIff p23ZPP) of
                        (MkSomeTriposPred @ed12 rED12, MkSomeTriposPred @al12 rAL12, MkSomeTriposPred @ed13 rED13, MkSomeTriposPred @al13 rAL13, MkSomeTriposPred @pd23 rPD23, MkSomeTriposPred @pa23 rPA23) ->
                            case (hpMeet hpZPP (allOk @ed12) (allOk @al12), hpMeet hpZPP (allOk @ed13) (allOk @al13), hpMeet hpZPP (allOk @pd23) (allOk @pa23), trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @eqZZ p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @dom2' p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @eqZZ p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @dom2' p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @dom1 p23ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @dom2 p23ZPP) of
                                (MkSomeMeet _ mr12 _, MkSomeMeet _ mr13 _, MkSomeMeet _ mr23 _, MkSomeTriposPred @ez12 rEZ12, MkSomeTriposPred @dm12 rDM12, MkSomeTriposPred @ez13 rEZ13, MkSomeTriposPred @dm13 rDM13, MkSomeTriposPred @pd1 rPD1, MkSomeTriposPred @pd2 rPD2) ->
                                    case (hpMeet hpZPP (allOk @ez12) (allOk @dm12), hpMeet hpZPP (allOk @ez13) (allOk @dm13), hpMeet hpZPP (allOk @pd1) (allOk @pd2), trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @iffR q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @iffR q124, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pIff q134) of
                                        (MkSomeMeet _ mrED12 _, MkSomeMeet _ mrED13 _, MkSomeMeet _ mrPD _, MkSomeTriposPred @qi1 rQI1, MkSomeTriposPred @qi2 rQI2, MkSomeTriposPred @qi3 rQI3) ->
                                            case (trForallTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @qi1 q234, trForallTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @qi2 q234, trForallTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @qi3 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @_ q234) of
                                                (MkSomeTriposPred @allQ1 aQ1, MkSomeTriposPred @allQ2 aQ2, MkSomeTriposPred aQ3, MkSomeTriposPred @qM rQM) ->
                                                    case (trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @allQ1 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @allQ2 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @r12 q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @ev13' q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @r12 q124, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @ev13' q124, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pe12 q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pe13 q134) of
                                                        (MkSomeTriposPred rQA1, MkSomeTriposPred rQA2, MkSomeTriposPred @qr1 rQR1, MkSomeTriposPred @qe1 rQE1, MkSomeTriposPred @qr2 rQR2, MkSomeTriposPred @qe2 rQE2, MkSomeTriposPred @qp1 rQP1, MkSomeTriposPred @qp2 rQP2) ->
                                                            case (triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qr1 @qe1, triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qr2 @qe2, triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qp1 @qp2) of
                                                                (MkSome3 iff1, MkSome3 iff2, MkSome3 iff3) ->
                                                                    case (hpMeet hpQzpp (allOk @qM) (allOk @qp1), hpMeet hpQzpp (allOk @qM) (allOk @qp2)) of
                                                                        (MkSomeMeet _ m1 _, MkSomeMeet _ m2 _) ->
                                                                            let sp12 = hpTrans hpZPP (triMeetL tp mr) (preFwd (triReidxMeetEq tp p12ZPP mrLam rED12 rAL12 rL12 mr12))
                                                                                sp13 = hpTrans hpZPP (triMeetR tp mr) (preFwd (triReidxMeetEq tp p13ZPP mrLam rED13 rAL13 rL13 mr13))
                                                                                toPD1 = hpTrans hpZPP sp12 (hpTrans hpZPP (triMeetL tp mr12) (hpTrans hpZPP (preFwd (triReidxMeetEq tp p12ZPP mrEqDom rEZ12 rDM12 rED12 mrED12)) (hpTrans hpZPP (triMeetR tp mrED12) (preFwd (triReidxSquare tp p12ZPP sndZP p23ZPP fstPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rDom2' rDM12 rDom1 rPD1)))))
                                                                                toPD2 = hpTrans hpZPP sp13 (hpTrans hpZPP (triMeetL tp mr13) (hpTrans hpZPP (preFwd (triReidxMeetEq tp p13ZPP mrEqDom rEZ13 rDM13 rED13 mrED13)) (hpTrans hpZPP (triMeetR tp mrED13) (preFwd (triReidxSquare tp p13ZPP sndZP p23ZPP sndPP (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel) (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel)) rDom2' rDM13 rDom2 rPD2)))))
                                                                                toPD23 = hpTrans hpZPP (triMeetIntro tp mrPD toPD1 toPD2) (preBwd (triReidxMeetEq tp p23ZPP mrDom12 rPD1 rPD2 rPD23 mrPD))
                                                                                toQ1 = hpTrans hpQzpp (trReidxMono tp q234 rQM rQA1 (hpTrans hpZPP sp12 (hpTrans hpZPP (triMeetR tp mr12) (preFwd (trBCForall tp pbS1 rQI1 aQ1 aAllLam rAL12))))) (hpTrans hpQzpp (trForallAdjFwd tp q234 aQ1 rQA1 (hpRefl hpZPP (allOk @allQ1))) (preFwd (triIffReidx tp q123 iffR rQR1 rQE1 rQI1 iff1)))
                                                                                toQ2 = hpTrans hpQzpp (trReidxMono tp q234 rQM rQA2 (hpTrans hpZPP sp13 (hpTrans hpZPP (triMeetR tp mr13) (preFwd (trBCForall tp pbS2 rQI2 aQ2 aAllLam rAL13))))) (hpTrans hpQzpp (trForallAdjFwd tp q234 aQ2 rQA2 (hpRefl hpZPP (allOk @allQ2))) (preFwd (triIffReidx tp q124 iffR rQR2 rQE2 rQI2 iff2)))
                                                                                eR = triReidxSquare tp q123 p12XZP q124 p12XZP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj12Rel)) rR12 rQR1 rR12 rQR2
                                                                                e1 = triReidxSquare tp q123 p13XZP q134 p12XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel)) rEv13' rQE1 rPE12 rQP1
                                                                                e2 = triReidxSquare tp q124 p13XZP q134 p13XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel)) rEv13' rQE2 rPE13 rQP2
                                                                                fwd = hpTrans hpQzpp (triIffElimL tp iff2 (hpTrans hpQzpp (triMeetL tp m1) toQ2) (hpTrans hpQzpp (triIffElimR tp iff1 (hpTrans hpQzpp (triMeetL tp m1) toQ1) (hpTrans hpQzpp (triMeetR tp m1) (preBwd e1))) (preFwd eR))) (preFwd e2)
                                                                                bwd = hpTrans hpQzpp (triIffElimL tp iff1 (hpTrans hpQzpp (triMeetL tp m2) toQ1) (hpTrans hpQzpp (triIffElimR tp iff2 (hpTrans hpQzpp (triMeetL tp m2) toQ2) (hpTrans hpQzpp (triMeetR tp m2) (preBwd e2))) (preBwd eR))) (preFwd e1)
                                                                                toPA23 = hpTrans hpZPP (trForallAdjBwd tp q234 aQ3 rQM (hpTrans hpQzpp (triIffIntro tp iff3 m1 fwd m2 bwd) (preBwd (triIffReidx tp q134 iffP rQP1 rQP2 rQI3 iff3)))) (preBwd (trBCForall tp pbS3 rQI3 aQ3 aAllIff rPA23))
                                                                             in hpTrans hpZPP (triMeetIntro tp mr23 toPD23 toPA23) (preBwd (triReidxMeetEq tp p23ZPP mrEqPow rPD23 rPA23 rP23 mr23))
            , tmTotal = \rDiagZ eF ->
                -- Use HasPowerCarrier: sec = <id, curryR relR> : Z -> Z x TPred prop x!
                let curryF = pcCurryFun pc @x @z @okZ @relR
                    sec = pairSetFun (idSetFun @z @okZ) curryF
                    idXC = pairMapSetFun (idSetFun @x @okX) curryF
                    sndXZ = sndSetFun @x @z @okX @okZ
                    sndXP = sndSetFun @x @(TPred prop x) @okX @(AllOk (TPred prop x))
                    dfXP = diagFstSetFun @x @(TPred prop x) @okX @(AllOk (TPred prop x))
                    dfXZ = diagFstSetFun @x @z @okX @okZ
                    p12XXP = proj12SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
                    p13XXP = proj13SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
                    p23XXP = proj23SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
                    p3XXP = proj3SetFun @x @x @(TPred prop x) @okX @okX @(AllOk (TPred prop x))
                    p12XXZ = proj12SetFun @x @x @z @okX @okX @okZ
                    p13XXZ = proj13SetFun @x @x @z @okX @okX @okZ
                    p23XXZ = proj23SetFun @x @x @z @okX @okX @okZ
                    p3XXZ = proj3SetFun @x @x @z @okX @okX @okZ
                    tripC :: SetFun (TriTriple x x z) (TriTriple x x (TPred prop x)) (TripleOk x x z okX okX okZ) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) (TripCurryRel x z (TPred prop x) (curryR x z relR))
                    tripC =
                        MkSetFun
                            (\(MkTripleOk ox1 ox2 oz) -> case sfTotal curryF oz of MkSomeRelOut op r -> MkSomeRelOut (MkTripleOk ox1 ox2 op) (MkTripCurryRel r))
                            (\(MkTripleOk _ _ oz) (MkTripCurryRel r1) (MkTripCurryRel r2) -> case sfFun curryF oz r1 r2 of Refl -> Refl)
                            (\(MkTripleOk ox1 ox2 oz) (MkTripCurryRel r) -> MkTripleOk ox1 ox2 (sfCodOk curryF oz r))
                    secC :: SetFun (TriPair x z) (TriTriple x z (TPred prop x)) (PairOk x z okX okZ) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairSecCurryRel x z (TPred prop x) (curryR x z relR))
                    secC =
                        MkSetFun
                            (\(MkPairOk ox oz) -> case sfTotal curryF oz of MkSomeRelOut op r -> MkSomeRelOut (MkTripleOk ox oz op) (MkPairSecCurryRel r))
                            (\(MkPairOk _ oz) (MkPairSecCurryRel r1) (MkPairSecCurryRel r2) -> case sfFun curryF oz r1 r2 of Refl -> Refl)
                            (\(MkPairOk ox oz) (MkPairSecCurryRel r) -> MkTripleOk ox oz (sfCodOk curryF oz r))
                    pbSt :: SetPullback (TriPair x (TPred prop x)) z (TPred prop x) (TriPair x z) (PairOk x (TPred prop x) okX (AllOk (TPred prop x))) okZ (AllOk (TPred prop x)) (PairOk x z okX okZ) (SndRel x (TPred prop x)) (curryR x z relR) (PairMapRel x z x (TPred prop x) (IdRel x) (curryR x z relR)) (SndRel x z)
                    pbSt =
                        MkSetPullback
                            { spF = sndXP
                            , spG = curryF
                            , spP1 = idXC
                            , spP2 = sndXZ
                            , spComm = \(MkPairOk _ oz) (MkPairMapRel MkIdRel rc) MkSndRel MkSndRel rc' -> sfFun curryF oz rc rc'
                            , spFill = \(MkPairOk ox _) oz MkSndRel rc -> MkSomePbWitness (MkPairOk ox oz) (MkPairMapRel MkIdRel rc) MkSndRel
                            }
                    pbEx :: SetPullback (TriTriple x x (TPred prop x)) z (TPred prop x) (TriTriple x x z) (TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) okZ (AllOk (TPred prop x)) (TripleOk x x z okX okX okZ) (Proj3Rel x x (TPred prop x)) (curryR x z relR) (TripCurryRel x z (TPred prop x) (curryR x z relR)) (Proj3Rel x x z)
                    pbEx =
                        MkSetPullback
                            { spF = p3XXP
                            , spG = curryF
                            , spP1 = tripC
                            , spP2 = p3XXZ
                            , spComm = \(MkTripleOk _ _ oz) (MkTripCurryRel rc) MkProj3Rel MkProj3Rel rc' -> sfFun curryF oz rc rc'
                            , spFill = \(MkTripleOk ox1 ox2 _) oz MkProj3Rel rc -> MkSomePbWitness (MkTripleOk ox1 ox2 oz) (MkTripCurryRel rc) MkProj3Rel
                            }
                    pbLm :: SetPullback (TriTriple x z (TPred prop x)) z (TriPair z (TPred prop x)) (TriPair x z) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) okZ (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (PairOk x z okX okZ) (Proj23Rel x z (TPred prop x)) (PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)) (PairSecCurryRel x z (TPred prop x) (curryR x z relR)) (SndRel x z)
                    pbLm =
                        MkSetPullback
                            { spF = p23XZP
                            , spG = sec
                            , spP1 = secC
                            , spP2 = sndXZ
                            , spComm = \(MkPairOk _ oz) (MkPairSecCurryRel rc) MkSndRel MkProj23Rel (MkPairRel MkIdRel rc') ->
                                case sfFun curryF oz rc rc' of Refl -> Refl
                            , spFill = \(MkTripleOk ox _ _) oz MkProj23Rel (MkPairRel MkIdRel rc) -> MkSomePbWitness (MkPairOk ox oz) (MkPairSecCurryRel rc) MkSndRel
                            }
                    extId :: SetFunExtEq z z okZ (IdRel z) (TriCompRel z (TriPair z (TPred prop x)) z (FstRel z (TPred prop x)) (PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)))
                    extId =
                        MkSetFunExtEq
                            (\oz MkIdRel -> case sfTotal curryF oz of MkSomeRelOut _ rc -> MkTriCompRel (MkPairRel MkIdRel rc) MkFstRel)
                            (\_ (MkTriCompRel (MkPairRel MkIdRel _) MkFstRel) -> MkIdRel)
                    extDiag :: SetFunExtEq z (TriPair z z) okZ (DiagRel z) (TriCompRel z (TriPair z (TPred prop x)) (TriPair z z) (DiagFstRel z (TPred prop x)) (PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)))
                    extDiag =
                        MkSetFunExtEq
                            (\oz MkDiagRel -> case sfTotal curryF oz of MkSomeRelOut _ rc -> MkTriCompRel (MkPairRel MkIdRel rc) MkDiagFstRel)
                            (\_ (MkTriCompRel (MkPairRel MkIdRel _) MkDiagFstRel) -> MkDiagRel)
                    extSndC :: SetFunExtEq z (TPred prop x) okZ (curryR x z relR) (TriCompRel z (TriPair z (TPred prop x)) (TPred prop x) (SndRel z (TPred prop x)) (PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)))
                    extSndC =
                        MkSetFunExtEq
                            (\_ rc -> MkTriCompRel (MkPairRel MkIdRel rc) MkSndRel)
                            (\_ (MkTriCompRel (MkPairRel MkIdRel rc) MkSndRel) -> rc)
                 in case (trReidxTot tp @z @(TriPair z (TPred prop x)) @okZ @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)) @eqDom sec, trReidxTot tp @z @(TriPair z (TPred prop x)) @okZ @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)) @allLam sec, trReidxTot tp @z @(TriPair z (TPred prop x)) @okZ @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)) @relLam sec, trReidxTot tp @z @(TriPair z (TPred prop x)) @okZ @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)) @eqZZ sec, trReidxTot tp @z @(TriPair z (TPred prop x)) @okZ @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairRel z z (TPred prop x) (IdRel z) (curryR x z relR)) @dom2' sec, trReidxTot tp @z @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(curryR x z relR) @domP curryF, trReidxTot tp @z @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(curryR x z relR) @strictP curryF, trReidxTot tp @z @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(curryR x z relR) @extP curryF) of
                        (MkSomeTriposPred @sED rSED, MkSomeTriposPred @sAL rSAL, MkSomeTriposPred rSLam, MkSomeTriposPred @sEZ rSEZ, MkSomeTriposPred @sDom2 rSDom2, MkSomeTriposPred rCDom, MkSomeTriposPred @cSt rCSt, MkSomeTriposPred @cEx rCEx) ->
                            case (hpMeet hpZ (allOk @sED) (allOk @sAL), hpMeet hpZ (allOk @sEZ) (allOk @sDom2), hpMeet hpZ (allOk @cSt) (allOk @cEx), trReidxTot tp @(TriPair x z) @(TriPair x (TPred prop x)) @(PairOk x z okX okZ) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(PairMapRel x z x (TPred prop x) (IdRel x) (curryR x z relR)) @evTr idXC, trReidxTot tp @(TriPair x z) @(TriPair x (TPred prop x)) @(PairOk x z okX okZ) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(PairMapRel x z x (TPred prop x) (IdRel x) (curryR x z relR)) @eqXX idXC, trReidxTot tp @(TriPair x z) @(TriPair x (TPred prop x)) @(PairOk x z okX okZ) @(PairOk x (TPred prop x) okX (AllOk (TPred prop x))) @(PairMapRel x z x (TPred prop x) (IdRel x) (curryR x z relR)) @strictImp idXC, trReidxTot tp @(TriPair x z) @(TriPair x x) @(PairOk x z okX okZ) @(PairOk x x okX okX) @(DiagFstRel x z) @eqX dfXZ) of
                                (MkSomeMeet _ mrSLam _, MkSomeMeet _ mrSED _, MkSomeMeet _ mrCDom _, MkSomeTriposPred @cEv rCEv, MkSomeTriposPred @cEqXX rCEqXX, MkSomeTriposPred @cStImp rCStImp, MkSomeTriposPred rDfXZ) ->
                                    case (trForallTot tp @(TriPair x z) @z @(PairOk x z okX okZ) @okZ @(SndRel x z) @cStImp sndXZ, trReidxTot tp @(TriPair x z) @z @(PairOk x z okX okZ) @okZ @(SndRel x z) @_ sndXZ, hpImp hpXZ (allOk @cEv) (allOk @cEqXX), trReidxTot tp @(TriTriple x x z) @(TriTriple x x (TPred prop x)) @(TripleOk x x z okX okX okZ) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(TripCurryRel x z (TPred prop x) (curryR x z relR)) @eq12 tripC, trReidxTot tp @(TriTriple x x z) @(TriTriple x x (TPred prop x)) @(TripleOk x x z okX okX okZ) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(TripCurryRel x z (TPred prop x) (curryR x z relR)) @ev13 tripC, trReidxTot tp @(TriTriple x x z) @(TriTriple x x (TPred prop x)) @(TripleOk x x z okX okX okZ) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(TripCurryRel x z (TPred prop x) (curryR x z relR)) @ev23 tripC, trReidxTot tp @(TriTriple x x z) @(TriTriple x x (TPred prop x)) @(TripleOk x x z okX okX okZ) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(TripCurryRel x z (TPred prop x) (curryR x z relR)) @mEqEv tripC, trReidxTot tp @(TriTriple x x z) @(TriTriple x x (TPred prop x)) @(TripleOk x x z okX okX okZ) @(TripleOk x x (TPred prop x) okX okX (AllOk (TPred prop x))) @(TripCurryRel x z (TPred prop x) (curryR x z relR)) @extImp tripC) of
                                        (MkSomeTriposPred aCSt, MkSomeTriposPred @sndDiagZ rSndDiagZ, MkSomeImp _ irCSt, MkSomeTriposPred @tEq rTEq, MkSomeTriposPred @tEv1 rTEv1, MkSomeTriposPred @tEv2 rTEv2, MkSomeTriposPred @tMEqEv rTMEqEv, MkSomeTriposPred @tExtImp rTExtImp) ->
                                            case (trForallTot tp @(TriTriple x x z) @z @(TripleOk x x z okX okX okZ) @okZ @(Proj3Rel x x z) @tExtImp p3XXZ, trReidxTot tp @(TriTriple x x z) @z @(TripleOk x x z okX okX okZ) @okZ @(Proj3Rel x x z) @_ p3XXZ, hpMeet hpXXZ (allOk @tEq) (allOk @tEv1), hpImp hpXXZ (allOk @tMEqEv) (allOk @tEv2), trReidxTot tp @(TriTriple x x z) @(TriPair x x) @(TripleOk x x z okX okX okZ) @(PairOk x x okX okX) @(Proj12Rel x x z) @eqX p12XXZ, trReidxTot tp @(TriTriple x x z) @(TriPair x z) @(TripleOk x x z okX okX okZ) @(PairOk x z okX okZ) @(Proj13Rel x x z) @relR p13XXZ, trReidxTot tp @(TriTriple x x z) @(TriPair x z) @(TripleOk x x z okX okX okZ) @(PairOk x z okX okZ) @(Proj23Rel x x z) @relR p23XXZ) of
                                                (MkSomeTriposPred aCEx, MkSomeTriposPred @p3DiagZ rP3DiagZ, MkSomeMeet _ mrTEqEv _, MkSomeImp _ irTExt, MkSomeTriposPred @xxzEq rXXZEq, MkSomeTriposPred @xxzR1 rXXZR1, MkSomeTriposPred rXXZR2) ->
                                                    case (hpMeet hpXXZ (allOk @xxzEq) (allOk @xxzR1), trReidxTot tp @(TriTriple x x z) @(TriPair x z) @(TripleOk x x z okX okX okZ) @(PairOk x z okX okZ) @(Proj13Rel x x z) @cEv p13XXZ, trReidxTot tp @(TriTriple x x z) @(TriPair x z) @(TripleOk x x z okX okX okZ) @(PairOk x z okX okZ) @(Proj23Rel x x z) @cEv p23XXZ, trReidxTot tp @(TriPair x z) @(TriTriple x z (TPred prop x)) @(PairOk x z okX okZ) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairSecCurryRel x z (TPred prop x) (curryR x z relR)) @iffR secC, trReidxTot tp @(TriPair x z) @(TriTriple x z (TPred prop x)) @(PairOk x z okX okZ) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairSecCurryRel x z (TPred prop x) (curryR x z relR)) @r12 secC, trReidxTot tp @(TriPair x z) @(TriTriple x z (TPred prop x)) @(PairOk x z okX okZ) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairSecCurryRel x z (TPred prop x) (curryR x z relR)) @ev13' secC) of
                                                        (MkSomeMeet _ mrXXZ _, MkSomeTriposPred rP13CEv, MkSomeTriposPred rP23CEv, MkSomeTriposPred @lIff rLIff, MkSomeTriposPred @lR12 rLR12, MkSomeTriposPred @lEv13 rLEv13) ->
                                                            case (trForallTot tp @(TriPair x z) @z @(PairOk x z okX okZ) @okZ @(SndRel x z) @lIff sndXZ, triIffTot tp @(TriPair x z) @(PairOk x z okX okZ) @lR12 @lEv13, trReidxTot tp @(TriPair x z) @(TriPair x z) @(PairOk x z okX okZ) @(PairOk x z okX okZ) @(IdRel (TriPair x z)) @relR (idSetFun @(TriPair x z) @(PairOk x z okX okZ)), hpMeet hpXZ (allOk @sndDiagZ) (allOk @cEv), hpMeet hpXXZ (allOk @p3DiagZ) (allOk @tMEqEv), hpMeet hpXZ (allOk @sndDiagZ) (allOk @lR12), hpMeet hpXZ (allOk @sndDiagZ) (allOk @lEv13)) of
                                                                (MkSomeTriposPred aCLam, MkSome3 iffL, MkSomeTriposPred rIdR, MkSomeMeet _ mSt _, MkSomeMeet _ mEx _, MkSomeMeet _ mL1 _, MkSomeMeet _ mL2 _) ->
                                                                    let betaC = pcBeta pc rEvTr rCEv
                                                                        -- 1. diagZ |- sec* eqZZ
                                                                        toSEZ = preFwd (triReidxCompExt tp sec dfZP (diagSetFun @z @okZ) extDiag rEqZZ rSEZ rDiagZ)
                                                                        -- 2. diagZ |- curryF* strictP
                                                                        stBody = hpTrans hpXZ (triImpIntro tp irCSt mSt (hpTrans hpXZ (triMeetR tp mSt) (hpTrans hpXZ (preFwd betaC) (hpTrans hpXZ (strictRX rDfXZ) (preFwd (triReidxCompExt tp idXC dfXP dfXZ (MkSetFunExtEq (\(MkPairOk _ oz) MkDiagFstRel -> case sfTotal curryF oz of MkSomeRelOut _ rc -> MkTriCompRel (MkPairMapRel MkIdRel rc) MkDiagFstRel) (\_ (MkTriCompRel (MkPairMapRel MkIdRel _) MkDiagFstRel) -> MkDiagFstRel)) rPowEqXX rCEqXX rDfXZ)))))) (preBwd (triReidxImpEq tp idXC irStrict rCEv rCEqXX rCStImp irCSt))
                                                                        toCSt = hpTrans hpZ (trForallAdjBwd tp sndXZ aCSt rSndDiagZ stBody) (preBwd (trBCForall tp pbSt rCStImp aCSt aStrict rCSt))
                                                                        -- 3. diagZ |- curryF* extP
                                                                        exBody =
                                                                            let spME = hpTrans hpXXZ (triMeetR tp mEx) (preFwd (triReidxMeetEq tp tripC mrPowEqEv rTEq rTEv1 rTMEqEv mrTEqEv))
                                                                                toEqX = hpTrans hpXXZ spME (hpTrans hpXXZ (triMeetL tp mrTEqEv) (preBwd (triReidxCompExt tp tripC p12XXP p12XXZ (MkSetFunExtEq (\(MkTripleOk _ _ oz) MkProj12Rel -> case sfTotal curryF oz of MkSomeRelOut _ rc -> MkTriCompRel (MkTripCurryRel rc) MkProj12Rel) (\_ (MkTriCompRel (MkTripCurryRel _) MkProj12Rel) -> MkProj12Rel)) rPowEq12 rTEq rXXZEq)))
                                                                                toR1 = hpTrans hpXXZ spME (hpTrans hpXXZ (triMeetR tp mrTEqEv) (hpTrans hpXXZ (preFwd (triReidxSquare tp tripC p13XXP p13XXZ idXC (MkSetFunExtEq (\_ (MkTriCompRel (MkTripCurryRel rc) MkProj13Rel) -> MkTriCompRel MkProj13Rel (MkPairMapRel MkIdRel rc)) (\_ (MkTriCompRel MkProj13Rel (MkPairMapRel MkIdRel rc)) -> MkTriCompRel (MkTripCurryRel rc) MkProj13Rel)) rPowEv13 rTEv1 rCEv rP13CEv)) (trReidxMono tp p13XXZ rP13CEv rXXZR1 (preFwd betaC))))
                                                                                toEv2 = hpTrans hpXXZ (hpTrans hpXXZ (triMeetIntro tp mrXXZ toEqX toR1) (extRX rXXZEq rXXZR1 rXXZR2 mrXXZ)) (hpTrans hpXXZ (trReidxMono tp p23XXZ rXXZR2 rP23CEv (preBwd betaC)) (preBwd (triReidxSquare tp tripC p23XXP p23XXZ idXC (MkSetFunExtEq (\_ (MkTriCompRel (MkTripCurryRel rc) MkProj23Rel) -> MkTriCompRel MkProj23Rel (MkPairMapRel MkIdRel rc)) (\_ (MkTriCompRel MkProj23Rel (MkPairMapRel MkIdRel rc)) -> MkTriCompRel (MkTripCurryRel rc) MkProj23Rel)) rPowEv23 rTEv2 rCEv rP23CEv)))
                                                                             in hpTrans hpXXZ (triImpIntro tp irTExt mEx toEv2) (preBwd (triReidxImpEq tp tripC irExt rTMEqEv rTEv2 rTExtImp irTExt))
                                                                        toCEx = hpTrans hpZ (trForallAdjBwd tp p3XXZ aCEx rP3DiagZ exBody) (preBwd (trBCForall tp pbEx rTExtImp aCEx aExt rCEx))
                                                                        toSDom2 = hpTrans hpZ (hpTrans hpZ (triMeetIntro tp mrCDom toCSt toCEx) (preBwd (triReidxMeetEq tp curryF mrDom rCSt rCEx rCDom mrCDom))) (preFwd (triReidxCompExt tp sec sndZP curryF extSndC rDom2' rSDom2 rCDom))
                                                                        toSED = hpTrans hpZ (triMeetIntro tp mrSED toSEZ toSDom2) (preBwd (triReidxMeetEq tp sec mrEqDom rSEZ rSDom2 rSED mrSED))
                                                                        -- 4. diagZ |- sec* allLam
                                                                        eLR = preEquivTrans hpXZ (preEquivSym (triReidxCompExt tp secC p12XZP (idSetFun @(TriPair x z) @(PairOk x z okX okZ)) (MkSetFunExtEq (\(MkPairOk _ oz) MkIdRel -> case sfTotal curryF oz of MkSomeRelOut _ rc -> MkTriCompRel (MkPairSecCurryRel rc) MkProj12Rel) (\_ (MkTriCompRel (MkPairSecCurryRel _) MkProj12Rel) -> MkIdRel)) rR12 rLR12 rIdR)) (trReidxId tp rIdR)
                                                                        eLE = preEquivTrans hpXZ (preEquivSym (triReidxCompExt tp secC p13XZP idXC (MkSetFunExtEq (\_ (MkPairMapRel MkIdRel rc) -> MkTriCompRel (MkPairSecCurryRel rc) MkProj13Rel) (\_ (MkTriCompRel (MkPairSecCurryRel rc) MkProj13Rel) -> MkPairMapRel MkIdRel rc)) rEv13' rLEv13 rCEv)) betaC
                                                                        lamBody = hpTrans hpXZ (triIffIntro tp iffL mL1 (hpTrans hpXZ (triMeetR tp mL1) (hpTrans hpXZ (preFwd eLR) (preBwd eLE))) mL2 (hpTrans hpXZ (triMeetR tp mL2) (hpTrans hpXZ (preFwd eLE) (preBwd eLR)))) (preBwd (triIffReidx tp secC iffR rLR12 rLEv13 rLIff iffL))
                                                                        toSAL = hpTrans hpZ (trForallAdjBwd tp sndXZ aCLam rSndDiagZ lamBody) (preBwd (trBCForall tp pbLm rLIff aCLam aAllLam rSAL))
                                                                        toSLam = hpTrans hpZ (triMeetIntro tp mrSLam toSED toSAL) (preBwd (triReidxMeetEq tp sec mrLam rSED rSAL rSLam mrSLam))
                                                                     in hpTrans hpZ toSLam (triGraphExists tp sec fstZP extId rSLam eF)
            }

{- | Power-object beta law: for any strict, extensional @relR@ on @X x Z@
(with @relR(x, z) |- eqZ(z, z)@), the pullback of @evTr@ along @id_X x lambda_r@
is bi-entailing with @relR@:
@(exists phi. relLam(z, phi) /\ evTr(x, phi)) <=> relR(x, z)@.
-}
triPowBeta ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {domP :: TPred prop (TPred prop x)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {relR :: TPred prop (TriPair x z)}
        {eqZZ :: TPred prop (TriPair z (TPred prop x))}
        {dom2' :: TPred prop (TriPair z (TPred prop x))}
        {eqDom :: TPred prop (TriPair z (TPred prop x))}
        {r12 :: TPred prop (TriTriple x z (TPred prop x))}
        {ev13' :: TPred prop (TriTriple x z (TPred prop x))}
        {imp12 :: TPred prop (TriTriple x z (TPred prop x))}
        {imp21 :: TPred prop (TriTriple x z (TPred prop x))}
        {iffR :: TPred prop (TriTriple x z (TPred prop x))}
        {allLam :: TPred prop (TriPair z (TPred prop x))}
        {relLam :: TPred prop (TriPair z (TPred prop x))}
        {lam23 :: TPred prop (TriTriple x z (TPred prop x))}
        {mLamEv :: TPred prop (TriTriple x z (TPred prop x))}
        {exLamEv :: TPred prop (TriPair x z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriLamSpec prop meetR impR reidxR allR x z okX okZ eqZ domP evTr relR eqZZ dom2' eqDom r12 ev13' imp12 imp21 iffR allLam relLam ->
    TriMor prop ent meetR reidxR exR z okZ eqZ (TPred prop x) (AllOk (TPred prop x)) eqPow relLam ->
    ( forall (dsZ :: TPred prop (TriPair x z)).
      reidxR (TriPair x z) (TriPair z z) (PairOk x z okX okZ) (PairOk z z okZ okZ) (DiagSndRel x z) eqZ dsZ ->
      ent (TriPair x z) (PairOk x z okX okZ) relR dsZ
    ) ->
    reidxR (TriTriple x z (TPred prop x)) (TriPair z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) relLam lam23 ->
    meetR (TriTriple x z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) lam23 ev13' mLamEv ->
    exR (TriTriple x z (TPred prop x)) (TriPair x z) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk x z okX okZ) (Proj12Rel x z (TPred prop x)) mLamEv exLamEv ->
    PreEquiv (ent (TriPair x z) (PairOk x z okX okZ)) exLamEv relR
triPowBeta tp (MkTriLamSpec _ _ _ rR12 _ iffR aAllLam mrLam) morLam strictRZ rLam23 mrLamEv eEx =
    let hpXZ = trFiber tp @(TriPair x z) @(PairOk x z okX okZ)
        hpXZP = trFiber tp @(TriTriple x z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x)))
        hpZP = trFiber tp @(TriPair z (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x)))
        p12XZP = proj12SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p23XZP = proj23SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        fstZP = fstSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        sndXZ = sndSetFun @x @z @okX @okZ
        diagZ = diagSetFun @z @okZ
        dsXZ = diagSndSetFun @x @z @okX @okZ
        pbTot :: SetPullback (TriPair z (TPred prop x)) (TriPair x z) z (TriTriple x z (TPred prop x)) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (PairOk x z okX okZ) okZ (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (FstRel z (TPred prop x)) (SndRel x z) (Proj23Rel x z (TPred prop x)) (Proj12Rel x z (TPred prop x))
        pbTot =
            MkSetPullback
                { spF = fstZP
                , spG = sndXZ
                , spP1 = p23XZP
                , spP2 = p12XZP
                , spComm = \_ MkProj23Rel MkProj12Rel MkFstRel MkSndRel -> Refl
                , spFill = \(MkPairOk oz _) (MkPairOk ox _) MkFstRel MkSndRel -> MkSomePbWitness (MkTripleOk ox oz MkAllOk) MkProj23Rel MkProj12Rel
                }
     in case (trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj23Rel x z (TPred prop x)) @allLam p23XZP, trReidxTot tp @z @(TriPair z z) @okZ @(PairOk z z okZ okZ) @(DiagRel z) @eqZ diagZ, trExistsTot tp @(TriPair z (TPred prop x)) @z @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @okZ @(FstRel z (TPred prop x)) @relLam fstZP, trReidxTot tp @(TriPair x z) @(TriPair z z) @(PairOk x z okX okZ) @(PairOk z z okZ okZ) @(DiagSndRel x z) @eqZ dsXZ, trExistsTot tp @(TriTriple x z (TPred prop x)) @(TriPair x z) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk x z okX okZ) @(Proj12Rel x z (TPred prop x)) @lam23 p12XZP) of
            (MkSomeTriposPred rP23All, MkSomeTriposPred @dZ rDZ, MkSomeTriposPred @exLam eLam, MkSomeTriposPred rDsZ, MkSomeTriposPred @exL23 eL23) ->
                case (trReidxTot tp @(TriPair x z) @z @(PairOk x z okX okZ) @okZ @(SndRel x z) @dZ sndXZ, trReidxTot tp @(TriPair x z) @z @(PairOk x z okX okZ) @okZ @(SndRel x z) @exLam sndXZ, hpMeet hpXZ (allOk @relR) (allOk @exL23), hpMeet hpXZP (allOk @r12) (allOk @lam23)) of
                    (MkSomeTriposPred rSndDZ, MkSomeTriposPred rSndEx, MkSomeMeet _ mrREx _, MkSomeMeet @mRL _ mrRL _) ->
                        case trExistsTot tp @(TriTriple x z (TPred prop x)) @(TriPair x z) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk x z okX okZ) @(Proj12Rel x z (TPred prop x)) @mRL p12XZP of
                            MkSomeTriposPred eMRL ->
                                let fwd =
                                        let toIff = hpTrans hpXZP (triMeetL tp mrLamEv) (hpTrans hpXZP (trReidxMono tp p23XZP rLam23 rP23All (triMeetR tp mrLam)) (trForallAdjFwd tp p23XZP aAllLam rP23All (hpRefl hpZP (allOk @allLam))))
                                         in trExistsAdjBwd tp p12XZP eEx rR12 (triIffElimR tp iffR toIff (triMeetR tp mrLamEv))
                                    bwd =
                                        let rToExL23 = hpTrans hpXZ (strictRZ rDsZ) (hpTrans hpXZ (preFwd (triReidxCompExt tp sndXZ diagZ dsXZ (MkSetFunExtEq (\(MkPairOk _ _) MkDiagSndRel -> MkTriCompRel MkSndRel MkDiagRel) (\_ (MkTriCompRel MkSndRel MkDiagRel) -> MkDiagSndRel)) rDZ rSndDZ rDsZ)) (hpTrans hpXZ (trReidxMono tp sndXZ rSndDZ rSndEx (tmTotal morLam rDZ eLam)) (preBwd (trBCExists tp pbTot rLam23 eL23 eLam rSndEx))))
                                            toFrob = hpTrans hpXZ (triMeetIntro tp mrREx (hpRefl hpXZ (allOk @relR)) rToExL23) (preBwd (triposFrobenius tp p12XZP rR12 (hpMeetSpec hpXZP mrRL) eMRL eL23 (hpMeetSpec hpXZ mrREx)))
                                            toIff = hpTrans hpXZP (triMeetR tp mrRL) (hpTrans hpXZP (trReidxMono tp p23XZP rLam23 rP23All (triMeetR tp mrLam)) (trForallAdjFwd tp p23XZP aAllLam rP23All (hpRefl hpZP (allOk @allLam))))
                                            step = triMeetIntro tp mrLamEv (triMeetR tp mrRL) (triIffElimL tp iffR toIff (triMeetL tp mrRL))
                                         in hpTrans hpXZ toFrob (triposExistsMono tp p12XZP eMRL eEx step)
                                 in MkPreEquiv fwd bwd

{- | Power-object uniqueness: any morphism @k : Z -> P(X)@ whose pullback of
@evTr@ equals @relR@ is equal to @lambda_r@.
-}
triPowUnique ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {z :: Type}
        {okZ :: z -> Type}
        {eqZ :: TPred prop (TriPair z z)}
        {evTr :: TPred prop (TriPair x (TPred prop x))}
        {eqXX :: TPred prop (TriPair x (TPred prop x))}
        {strictImp :: TPred prop (TriPair x (TPred prop x))}
        {strictP :: TPred prop (TPred prop x)}
        {eq12 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev13 :: TPred prop (TriTriple x x (TPred prop x))}
        {ev23 :: TPred prop (TriTriple x x (TPred prop x))}
        {mEqEv :: TPred prop (TriTriple x x (TPred prop x))}
        {extImp :: TPred prop (TriTriple x x (TPred prop x))}
        {extP :: TPred prop (TPred prop x)}
        {domP :: TPred prop (TPred prop x)}
        {pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x))}
        {allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))}
        {relR :: TPred prop (TriPair x z)}
        {eqZZ :: TPred prop (TriPair z (TPred prop x))}
        {dom2' :: TPred prop (TriPair z (TPred prop x))}
        {eqDom :: TPred prop (TriPair z (TPred prop x))}
        {r12 :: TPred prop (TriTriple x z (TPred prop x))}
        {ev13' :: TPred prop (TriTriple x z (TPred prop x))}
        {imp12 :: TPred prop (TriTriple x z (TPred prop x))}
        {imp21 :: TPred prop (TriTriple x z (TPred prop x))}
        {iffR :: TPred prop (TriTriple x z (TPred prop x))}
        {allLam :: TPred prop (TriPair z (TPred prop x))}
        {relLam :: TPred prop (TriPair z (TPred prop x))}
        {relK :: TPred prop (TriPair z (TPred prop x))}
        {k23 :: TPred prop (TriTriple x z (TPred prop x))}
        {mKEv :: TPred prop (TriTriple x z (TPred prop x))}
        {exKEv :: TPred prop (TriPair x z)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriLamSpec prop meetR impR reidxR allR x z okX okZ eqZ domP evTr relR eqZZ dom2' eqDom r12 ev13' imp12 imp21 iffR allLam relLam ->
    TriMor prop ent meetR reidxR exR z okZ eqZ (TPred prop x) (AllOk (TPred prop x)) eqPow relLam ->
    TriMor prop ent meetR reidxR exR z okZ eqZ (TPred prop x) (AllOk (TPred prop x)) eqPow relK ->
    reidxR (TriTriple x z (TPred prop x)) (TriPair z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) (Proj23Rel x z (TPred prop x)) relK k23 ->
    meetR (TriTriple x z (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) k23 ev13' mKEv ->
    exR (TriTriple x z (TPred prop x)) (TriPair x z) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk x z okX okZ) (Proj12Rel x z (TPred prop x)) mKEv exKEv ->
    PreEquiv (ent (TriPair x z) (PairOk x z okX okZ)) exKEv relR ->
    TriMorEq prop ent z okZ (TPred prop x) (AllOk (TPred prop x)) relK relLam
triPowUnique tp (MkTriPowEqSpec _ _ _ _ rPE12 rPE13 iffP aAllIff rDom1 _ mrDom12 mrEqPow) (MkTriLamSpec rEqZZ rDom2' mrEqDom rR12 rEv13' iffR aAllLam mrLam) morLam morK rK23 mrKEv eKEv eqK =
    let hpZP = trFiber tp @(TriPair z (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x)))
        hpXZP = trFiber tp @(TriTriple x z (TPred prop x)) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x)))
        hpQ = trFiber tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        hpZPP = trFiber tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        hpPP = trFiber tp @(TriPair (TPred prop x) (TPred prop x)) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x)))
        dsZP = diagSndSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        sndZP = sndSetFun @z @(TPred prop x) @okZ @(AllOk (TPred prop x))
        fstPP = fstSetFun @(TPred prop x) @(TPred prop x) @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p12XZP = proj12SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p23XZP = proj23SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p13XZP = proj13SetFun @x @z @(TPred prop x) @okX @okZ @(AllOk (TPred prop x))
        p12XPP = proj12SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13XPP = proj13SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23XPP = proj23SetFun @x @(TPred prop x) @(TPred prop x) @okX @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p12ZPP = proj12SetFun @z @(TPred prop x) @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p13ZPP = proj13SetFun @z @(TPred prop x) @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        p23ZPP = proj23SetFun @z @(TPred prop x) @(TPred prop x) @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q123 = q123SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q124 = q124SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q134 = q134SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        q234 = q234SetFun @x @z @(TPred prop x) @(TPred prop x) @okX @okZ @(AllOk (TPred prop x)) @(AllOk (TPred prop x))
        pbF :: SetPullback (TriTriple x z (TPred prop x)) (TriTriple x z (TPred prop x)) (TriPair x z) (TriQuad x z (TPred prop x) (TPred prop x)) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) (PairOk x z okX okZ) (QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) (Proj12Rel x z (TPred prop x)) (Proj12Rel x z (TPred prop x)) (Q124Rel x z (TPred prop x) (TPred prop x)) (Q123Rel x z (TPred prop x) (TPred prop x))
        pbF =
            MkSetPullback
                { spF = p12XZP
                , spG = p12XZP
                , spP1 = q124
                , spP2 = q123
                , spComm = \_ MkQ124Rel MkQ123Rel MkProj12Rel MkProj12Rel -> Refl
                , spFill = \(MkTripleOk ox oz _) (MkTripleOk _ _ _) MkProj12Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ox oz MkAllOk MkAllOk) MkQ124Rel MkQ123Rel
                }
     in triMorEqFromLeft tp morK morLam $
            case (trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @eqPow dsZP, trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @dom12 dsZP, trReidxTot tp @(TriPair z (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(DiagSndRel z (TPred prop x)) @dom1 dsZP, hpMeet hpXZP (allOk @k23) (allOk @r12), trReidxTot tp @(TriTriple x z (TPred prop x)) @(TriPair x z) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(PairOk x z okX okZ) @(Proj12Rel x z (TPred prop x)) @exKEv p12XZP) of
                (MkSomeTriposPred rDsP, MkSomeTriposPred rDsD12, MkSomeTriposPred rDsD1, MkSomeMeet _ mrKR _, MkSomeTriposPred rP12Ex) ->
                    case (trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @mKEv q124, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @k23 q123, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @ev13' q123) of
                        (MkSomeTriposPred @qKEv rQKEv, MkSomeTriposPred @qK1 rQK1, MkSomeTriposPred rQEv1) ->
                            case (trExistsTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @qKEv q123, hpMeet hpQ (allOk @qK1) (allOk @qKEv)) of
                                (MkSomeTriposPred @exQKEv eQKEv, MkSomeMeet @mQ _ mrQ _) ->
                                    case (hpMeet hpXZP (allOk @k23) (allOk @exQKEv), trExistsTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q123Rel x z (TPred prop x) (TPred prop x)) @mQ q123) of
                                        (MkSomeMeet _ mrKEx _, MkSomeTriposPred eMQ) ->
                                            case (trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @k23 q124, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x z (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x z (TPred prop x) okX okZ (AllOk (TPred prop x))) @(Q124Rel x z (TPred prop x) (TPred prop x)) @ev13' q124, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj12Rel z (TPred prop x) (TPred prop x)) @relK p12ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair z (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk z (TPred prop x) okZ (AllOk (TPred prop x))) @(Proj13Rel z (TPred prop x) (TPred prop x)) @relK p13ZPP, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @eqPow p23ZPP) of
                                                (MkSomeTriposPred @qK2 rQK2, MkSomeTriposPred @qEv2 rQEv2, MkSomeTriposPred @zk1 rZK1, MkSomeTriposPred @zk2 rZK2, MkSomeTriposPred @zEqP rZEqP) ->
                                                    case (hpMeet hpQ (allOk @qK2) (allOk @qEv2), hpMeet hpZPP (allOk @zk1) (allOk @zk2), trReidxTot tp @(TriTriple x (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel x (TPred prop x) (TPred prop x)) @allIff p23XPP) of
                                                        (MkSomeMeet _ mrQK2 _, MkSomeMeet @mZK _ mrZK _, MkSomeTriposPred @p23All rP23All) ->
                                                            case (trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @zk1 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @zk2 q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @mZK q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @zEqP q234, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @p23All q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pIff q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pe12 q134, trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple x (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk x (TPred prop x) (TPred prop x) okX (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q134Rel x z (TPred prop x) (TPred prop x)) @pe13 q134) of
                                                                (MkSomeTriposPred @qa1 rQA1, MkSomeTriposPred @qa2 rQA2, MkSomeTriposPred rQAM, MkSomeTriposPred rQAE, MkSomeTriposPred rQAll, MkSomeTriposPred rQIff, MkSomeTriposPred @qp1 rQP1, MkSomeTriposPred @qp2 rQP2) ->
                                                                    case (hpMeet hpQ (allOk @qa1) (allOk @qa2), triIffTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @qp1 @qp2, trReidxTot tp @(TriTriple z (TPred prop x) (TPred prop x)) @(TriPair (TPred prop x) (TPred prop x)) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(PairOk (TPred prop x) (TPred prop x) (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Proj23Rel z (TPred prop x) (TPred prop x)) @allIff p23ZPP) of
                                                                        (MkSomeMeet _ mrQA _, MkSome3 iffQ, MkSomeTriposPred @zAllIff rZAllIff) ->
                                                                            case trReidxTot tp @(TriQuad x z (TPred prop x) (TPred prop x)) @(TriTriple z (TPred prop x) (TPred prop x)) @(QuadOk x z (TPred prop x) (TPred prop x) okX okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(TripleOk z (TPred prop x) (TPred prop x) okZ (AllOk (TPred prop x)) (AllOk (TPred prop x))) @(Q234Rel x z (TPred prop x) (TPred prop x)) @zAllIff q234 of
                                                                                MkSomeTriposPred rQZAll ->
                                                                                    let toEqZ = tmStrictL morK rEqZZ
                                                                                        toDom2 = hpTrans hpZP (tmStrictR morK rDsP) (hpTrans hpZP (trReidxMono tp dsZP rDsP rDsD12 (triMeetL tp mrEqPow)) (hpTrans hpZP (trReidxMono tp dsZP rDsD12 rDsD1 (triMeetL tp mrDom12)) (preBwd (triReidxCompExt tp dsZP fstPP sndZP (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rDom1 rDsD1 rDom2'))))
                                                                                        toEqDom = triMeetIntro tp mrEqDom toEqZ toDom2
                                                                                        -- bwd: k(z, p) /\ evTr(x, p) |- relR(x, z)
                                                                                        iffBwd = hpTrans hpXZP (trExistsAdjFwd tp p12XZP eKEv rP12Ex (hpRefl (trFiber tp @(TriPair x z) @(PairOk x z okX okZ)) (allOk @exKEv))) (trReidxMono tp p12XZP rP12Ex rR12 (preFwd eqK))
                                                                                        -- fwd: k(z, p) /\ relR(x, z) |- evTr(x, p)
                                                                                        toExQ = hpTrans hpXZP (triMeetR tp mrKR) (hpTrans hpXZP (trReidxMono tp p12XZP rR12 rP12Ex (preBwd eqK)) (preBwd (trBCExists tp pbF rQKEv eQKEv eKEv rP12Ex)))
                                                                                        toFrob = hpTrans hpXZP (triMeetIntro tp mrKEx (triMeetL tp mrKR) toExQ) (preBwd (triposFrobenius tp q123 rQK1 (hpMeetSpec hpQ mrQ) eMQ eQKEv (hpMeetSpec hpXZP mrKEx)))
                                                                                        spQ2 = hpTrans hpQ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q124 mrKEv rQK2 rQEv2 rQKEv mrQK2))
                                                                                        toQA1 = hpTrans hpQ (triMeetL tp mrQ) (preFwd (triReidxSquare tp q123 p23XZP q234 p12ZPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel)) rK23 rQK1 rZK1 rQA1))
                                                                                        toQA2 = hpTrans hpQ spQ2 (hpTrans hpQ (triMeetL tp mrQK2) (preFwd (triReidxSquare tp q124 p23XZP q234 p13ZPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj23Rel)) rK23 rQK2 rZK2 rQA2)))
                                                                                        toQIff = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrQA toQA1 toQA2) (preBwd (triReidxMeetEq tp q234 mrZK rQA1 rQA2 rQAM mrQA))) (hpTrans hpQ (trReidxMono tp q234 rQAM rQAE (tmSingleVal morK rZK1 rZK2 rZEqP mrZK)) (hpTrans hpQ (trReidxMono tp q234 rQAE rQZAll (trReidxMono tp p23ZPP rZEqP rZAllIff (triMeetR tp mrEqPow))) (hpTrans hpQ (preFwd (triReidxSquare tp q234 p23ZPP q134 p23XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel)) rZAllIff rQZAll rP23All rQAll)) (hpTrans hpQ (trReidxMono tp q134 rQAll rQIff (trForallAdjFwd tp p23XPP aAllIff rP23All (hpRefl hpPP (allOk @allIff)))) (preFwd (triIffReidx tp q134 iffP rQP1 rQP2 rQIff iffQ))))))
                                                                                        toQP2 = hpTrans hpQ spQ2 (hpTrans hpQ (triMeetR tp mrQK2) (preFwd (triReidxSquare tp q124 p13XZP q134 p13XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel)) rEv13' rQEv2 rPE13 rQP2)))
                                                                                        stepQ = hpTrans hpQ (triIffElimR tp iffQ toQIff toQP2) (preFwd (triReidxSquare tp q134 p12XPP q123 p13XZP (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel)) rPE12 rQP1 rEv13' rQEv1))
                                                                                        iffFwd = hpTrans hpXZP toFrob (trExistsAdjBwd tp q123 eMQ rQEv1 stepQ)
                                                                                        toAllLam = trForallAdjBwd tp p23XZP aAllLam rK23 (triIffIntro tp iffR mrKR iffFwd mrKEv iffBwd)
                                                                                     in triMeetIntro tp mrLam toEqDom toAllLam

-- ---------------------------------------------------------------------------
-- 4. Local elementary topos record for Set[P]
-- ---------------------------------------------------------------------------

{- | Local elementary topos witness for @Set[P]@ over any 'Tripos' equipped with
'HasPowerCarrier': terminal object, binary products, equalizers, pullbacks,
subobject classifier @Omega@ with @true@ and characteristic morphisms, and power
objects @P(X)@ with membership monos and transpose morphisms.

See Note [Tripos-to-topos construction Set[P]] and
Note [Local topos record vs dependent-math ElementaryTopos] in
"Data.Realizability.Topos.Dependent".
-}
type TriposTopos ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    (forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type) ->
    Type
data TriposTopos prop ent meetR impR reidxR exR allR tr curryR where
    MkTriposTopos ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop)
            (curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type).
        { ttTripos :: Tripos prop ent meetR impR reidxR exR allR tr
        , ttPowerCarrier :: HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR
        , ttTermObj ::
            forall (eqUnit :: TPred prop (TriPair TriUnit TriUnit)).
            IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eqUnit ->
            TriObj prop ent meetR reidxR TriUnit (AllOk TriUnit) eqUnit
        , ttProdObj ::
            forall (x :: Type) (okX :: x -> Type) (eqX :: TPred prop (TriPair x x)) (y :: Type) (okY :: y -> Type) (eqY :: TPred prop (TriPair y y)) (e1 :: TPred prop (TriPair (TriPair x y) (TriPair x y))) (e2 :: TPred prop (TriPair (TriPair x y) (TriPair x y))) (eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))).
            TriObj prop ent meetR reidxR x okX eqX ->
            TriObj prop ent meetR reidxR y okY eqY ->
            TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY e1 e2 eqXY ->
            TriObj prop ent meetR reidxR (TriPair x y) (PairOk x y okX okY) eqXY
        , ttEqObj ::
            forall (x :: Type) (okX :: x -> Type) (eqX :: TPred prop (TriPair x x)) (y :: Type) (okY :: y -> Type) (eqY :: TPred prop (TriPair y y)) (relF :: TPred prop (TriPair x y)) (relG :: TPred prop (TriPair x y)) (fgMeet :: TPred prop (TriPair x y)) (exEq :: TPred prop x) (eqDom :: TPred prop (TriPair x x)) (eqE :: TPred prop (TriPair x x)).
            TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relF ->
            TriMor prop ent meetR reidxR exR x okX eqX y okY eqY relG ->
            TriEqObjSpec prop meetR reidxR exR x y okX okY eqX relF relG fgMeet exEq eqDom eqE ->
            TriObj prop ent meetR reidxR x okX eqE
        , ttOmegaObj ::
            forall (tr1 :: TPred prop (TriPair prop prop)) (tr2 :: TPred prop (TriPair prop prop)) (imp12 :: TPred prop (TriPair prop prop)) (imp21 :: TPred prop (TriPair prop prop)) (eqOm :: TPred prop (TriPair prop prop)).
            TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
            TriObj prop ent meetR reidxR prop (AllOk prop) eqOm
        , ttTrueMor ::
            forall (eqUnit :: TPred prop (TriPair TriUnit TriUnit)) (tr1 :: TPred prop (TriPair prop prop)) (tr2 :: TPred prop (TriPair prop prop)) (imp12 :: TPred prop (TriPair prop prop)) (imp21 :: TPred prop (TriPair prop prop)) (eqOm :: TPred prop (TriPair prop prop)) (relTrue :: TPred prop (TriPair TriUnit prop)).
            IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eqUnit ->
            TriOmegaSpec prop meetR impR reidxR tr tr1 tr2 imp12 imp21 eqOm ->
            reidxR (TriPair TriUnit prop) prop (PairOk TriUnit prop (AllOk TriUnit) (AllOk prop)) (AllOk prop) (SndRel TriUnit prop) tr relTrue ->
            TriMor prop ent meetR reidxR exR TriUnit (AllOk TriUnit) eqUnit prop (AllOk prop) eqOm relTrue
        , ttPowObj ::
            forall
                (x :: Type)
                (okX :: x -> Type)
                (eqX :: TPred prop (TriPair x x))
                (evTr :: TPred prop (TriPair x (TPred prop x)))
                (eqXX :: TPred prop (TriPair x (TPred prop x)))
                (strictImp :: TPred prop (TriPair x (TPred prop x)))
                (strictP :: TPred prop (TPred prop x))
                (eq12 :: TPred prop (TriTriple x x (TPred prop x)))
                (ev13 :: TPred prop (TriTriple x x (TPred prop x)))
                (ev23 :: TPred prop (TriTriple x x (TPred prop x)))
                (mEqEv :: TPred prop (TriTriple x x (TPred prop x)))
                (extImp :: TPred prop (TriTriple x x (TPred prop x)))
                (extP :: TPred prop (TPred prop x))
                (domP :: TPred prop (TPred prop x))
                (pe12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
                (pe13 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
                (pImp12 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
                (pImp21 :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
                (pIff :: TPred prop (TriTriple x (TPred prop x) (TPred prop x)))
                (allIff :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
                (dom1 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
                (dom2 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
                (dom12 :: TPred prop (TriPair (TPred prop x) (TPred prop x)))
                (eqPow :: TPred prop (TriPair (TPred prop x) (TPred prop x))).
            TriPowEqSpec prop meetR impR reidxR allR tr x okX eqX evTr eqXX strictImp strictP eq12 ev13 ev23 mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
            TriObj prop ent meetR reidxR (TPred prop x) (AllOk (TPred prop x)) eqPow
        } ->
        TriposTopos prop ent meetR impR reidxR exR allR tr curryR

-- | Every 'Tripos' with 'HasPowerCarrier' induces an elementary topos @Set[P]@.
triposToTopos ::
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
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriposTopos prop ent meetR impR reidxR exR allR tr curryR
triposToTopos tp pc =
    MkTriposTopos
        { ttTripos = tp
        , ttPowerCarrier = pc
        , ttTermObj = triTermObj tp
        , ttProdObj = triProdObj tp
        , ttEqObj = triEqObj tp
        , ttOmegaObj = triOmegaObj tp
        , ttTrueMor = triTrueMor tp
        , ttPowObj = triPowObj tp
        }

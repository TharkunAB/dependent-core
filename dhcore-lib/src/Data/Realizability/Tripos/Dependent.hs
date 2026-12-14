{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | The PCA realizability tripos @P_A@ ('realizabilityTripos') over any total
combinatory algebra @(a, app, k, s, eqv)@ ('IsCombinatoryAlgebra'), together
with concrete instances for the combinator term model ('combTermTripos'),
the @{S, K}@ algebra ('skTripos'), and Barker's Iota calculus ('iotaTripos').

See Note [PCA realizability tripos P_A].
-}
module Data.Realizability.Tripos.Dependent (
    -- * Realizability predicates and tracked entailment
    PEntails (..),
    PTopPred (..),
    PBotPred,
    PMeetPred (..),
    PMeetGraph (..),
    PJoinPred (..),
    PImpPred (..),
    PImpGraph (..),
    PReidxPred (..),
    PReidxGraph (..),
    PExistsPred (..),
    PExistsGraph (..),
    PForallPred (..),
    PForallGraph (..),
    PTrPred (..),

    -- * Fiber Heyting prealgebra and realizability tripos
    realizabilityHeytingPreorder,
    realizabilityTripos,

    -- * Concrete PCA realizability tripos instances
    combTermTripos,
    skTripos,
    iotaTripos,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (iotaIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Tripos.Dependent (
    AllOk (..),
    ChiRel (..),
    HeytingPreorder (..),
    IdRel (..),
    IsBot (..),
    IsImp (..),
    IsJoin (..),
    IsMeet (..),
    IsTop (..),
    PreEquiv (..),
    SetFun (..),
    SetPullback (..),
    SomeBot (..),
    SomeImp (..),
    SomeJoin (..),
    SomeMeet (..),
    SomePbWitness (..),
    SomeRelOut (..),
    SomeTop (..),
    SomeTriposPred (..),
    TPred,
    TriCompRel (..),
    Tripos (..),
 )
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp)
import Data.Combinator.Iota.Properties.Dependent (IotaStep)
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (iComb, iCombLaw)
import Data.Realizability.Topos.Limits.Dependent (
    B2C (..),
    CompC (..),
    ConstC (..),
    Fork1C (..),
    IdC (..),
    P1,
    P2,
    PairOps (..),
    RTPred,
    S1C (..),
    SatPred (..),
    kiComb,
    mkB2C,
    mkCompC,
    mkConstC,
    mkFork1C,
    mkIdC,
    mkPairOps,
    mkS1C,
    p1Eq,
    p2Eq,
    satPredIntro,
    satPredSat,
 )
import Data.Relation.Rewriting.Dependent (Conv)
import Data.Type.Equality.Dependent (Inspect (..), Matchability (Matchable), (:~:) (Refl))

{- Note [PCA realizability tripos P_A]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Given any total combinatory algebra @(a, app, k, s, eqv)@
('IsCombinatoryAlgebra'), the realizability tripos @P_A@ (Hyland, Johnstone,
and Pitts 1980; Pitts 2002; van Oosten 2008, section 2.2) has:

  * Truth-value carrier @Prop = RTPred a = a %Matchable -> Type@.
  * Fiber over @(i, okI)@: predicates @phi :: TPred (RTPred a) i@, ordered by
    uniformly tracked entailment ('PEntails'): there exists a single realizer
    @e :: a@ transforming every saturated realizer @r@ of @phi x@ into a
    saturated realizer @app e r@ of @psi x@, uniformly for all @x@ with
    @okI x@.
  * Heyting connectives realized by pure @{S, K}@ combinators:
      - 'PTopPred' and 'PBotPred' tracked by @I = S K K@;
      - 'PMeetPred' via Church pairs ('PairOps', 'mkFork1C');
      - 'PJoinPred' via Church-boolean tags (@K@ for left, @K I@ for right)
        and case combinator @r |-> ((P1 r) e1 e2) (P2 r)@ built from 'mkS1C'
        and 'mkConstC', requiring no primitive booleans and working uniformly
        in @CombTerm@, @{S, K}@, and Barker's Iota;
      - 'PImpPred' via @S@ for modus ponens and @B2 e pair@ for currying.
  * Uniform reindexing ('PReidxPred'), existential quantification
    ('PExistsPred'), universal quantification ('PForallPred'), Beck-Chevalley
    along all 'SetPullback' squares, and the generic predicate 'PTrPred' on
    @RTPred a@ tracked by @I@.

All combinators are constructed via the atomic builders of
"Data.Realizability.Topos.Limits.Dependent" so every definition compiles
rapidly and passes strict positivity and totality checks.
-}

-- ---------------------------------------------------------------------------
-- 1. Realizability predicates and tracked entailment
-- ---------------------------------------------------------------------------

-- | Uniformly tracked entailment @phi |-_i psi@ in the realizability tripos @P_A@.
type PEntails ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    Type
data PEntails a app eqv i okI phi psi where
    MkPEntails ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
        foreach (e :: a) ->
        (forall {x :: i}. okI x -> foreach (r :: a) -> SatPred a eqv (phi x) r -> SatPred a eqv (psi x) (app e r)) ->
        PEntails a app eqv i okI phi psi

-- | Top predicate in @P_A@.
data PTopPred (a :: Type) (i :: Type) (x :: i) (r :: a) where
    MkPTopPred :: forall {a :: Type} {i :: Type} {x :: i} {r :: a}. PTopPred a i x r

-- | Bottom predicate in @P_A@ (uninhabited).
data PBotPred (a :: Type) (i :: Type) (x :: i) (r :: a)

-- | Binary meet predicate in @P_A@ using Church pairs.
type PMeetPred ::
    forall (a :: Type) ->
    forall (m :: Matchability).
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    i %Matchable ->
    a %Matchable ->
    Type
data PMeetPred a app k s eqv i phi psi x r where
    MkPMeetPred ::
        forall {a :: Type} {m :: Matchability} {app :: a %m -> a %m -> a} {k :: a} {s :: a} {eqv :: a -> a -> Type} {i :: Type} {phi :: TPred (RTPred a) i} {psi :: TPred (RTPred a) i} {x :: i} {r :: a}.
        SatPred a eqv (phi x) (P1 app k r) ->
        SatPred a eqv (psi x) (P2 app k s r) ->
        PMeetPred a @m app k s eqv i phi psi x r

-- | Graph relation of binary meets in @P_A@.
type PMeetGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    Type
data PMeetGraph a app k s eqv i okI phi psi mp where
    MkPMeetGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
        PMeetGraph a app k s eqv i okI phi psi (PMeetPred a @m app k s eqv i phi psi)

-- | Binary join predicate in @P_A@ using Church-boolean tags @K@ and @K I@.
type PJoinPred ::
    forall (a :: Type) ->
    forall (m :: Matchability).
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    i %Matchable ->
    a %Matchable ->
    Type
data PJoinPred a app k s eqv i phi psi x r where
    MkPJoinL ::
        forall {a :: Type} {m :: Matchability} {app :: a %m -> a %m -> a} {k :: a} {s :: a} {eqv :: a -> a -> Type} {i :: Type} {phi :: TPred (RTPred a) i} {psi :: TPred (RTPred a) i} {x :: i} {r :: a}.
        eqv (P1 app k r) k ->
        SatPred a eqv (phi x) (P2 app k s r) ->
        PJoinPred a @m app k s eqv i phi psi x r
    MkPJoinR ::
        forall {a :: Type} {m :: Matchability} {app :: a %m -> a %m -> a} {k :: a} {s :: a} {eqv :: a -> a -> Type} {i :: Type} {phi :: TPred (RTPred a) i} {psi :: TPred (RTPred a) i} {x :: i} {r :: a}.
        eqv (P1 app k r) (app k (app (app s k) k)) ->
        SatPred a eqv (psi x) (P2 app k s r) ->
        PJoinPred a @m app k s eqv i phi psi x r

-- | Heyting implication predicate in @P_A@.
type PImpPred ::
    forall (a :: Type) ->
    forall (m :: Matchability).
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    i %Matchable ->
    a %Matchable ->
    Type
data PImpPred a app eqv i phi psi x r where
    MkPImpPred ::
        forall {a :: Type} {m :: Matchability} {app :: a %m -> a %m -> a} {eqv :: a -> a -> Type} {i :: Type} {phi :: TPred (RTPred a) i} {psi :: TPred (RTPred a) i} {x :: i} {r :: a}.
        (foreach (u :: a) -> SatPred a eqv (phi x) u -> SatPred a eqv (psi x) (app r u)) ->
        PImpPred a @m app eqv i phi psi x r

-- | Graph relation of Heyting implication in @P_A@.
type PImpGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    Type
data PImpGraph a app eqv i okI phi psi h where
    MkPImpGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
        PImpGraph a app eqv i okI phi psi (PImpPred a @m app eqv i phi psi)

-- | Reindexing predicate @f* phi@ in @P_A@.
data PReidxPred (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) j) (x :: i) (r :: a) where
    MkPReidxPred ::
        forall {a :: Type} {eqv :: a -> a -> Type} {i :: Type} {j :: Type} {f :: i -> j -> Type} {phi :: TPred (RTPred a) j} {x :: i} {y :: j} {r :: a}.
        f x y ->
        SatPred a eqv (phi y) r ->
        PReidxPred a eqv i j f phi x r

-- | Graph relation of reindexing in @P_A@.
type PReidxGraph ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (RTPred a) j ->
    TPred (RTPred a) i ->
    Type
data PReidxGraph a eqv i j okI okJ f phi psi where
    MkPReidxGraph ::
        forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) j).
        PReidxGraph a eqv i j okI okJ f phi (PReidxPred a eqv i j f phi)

-- | Existential quantifier predicate @exists_f phi@ in @P_A@.
data PExistsPred (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i) (y :: j) (r :: a) where
    MkPExistsPred ::
        forall {a :: Type} {eqv :: a -> a -> Type} {i :: Type} {j :: Type} {okI :: i -> Type} {f :: i -> j -> Type} {phi :: TPred (RTPred a) i} {x :: i} {y :: j} {r :: a}.
        okI x ->
        f x y ->
        SatPred a eqv (phi x) r ->
        PExistsPred a eqv i j okI f phi y r

-- | Graph relation of existential quantification in @P_A@.
type PExistsGraph ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) j ->
    Type
data PExistsGraph a eqv i j okI okJ f phi psi where
    MkPExistsGraph ::
        forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
        PExistsGraph a eqv i j okI okJ f phi (PExistsPred a eqv i j okI f phi)

-- | Universal quantifier predicate @forall_f phi@ in @P_A@.
data PForallPred (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i) (y :: j) (r :: a) where
    MkPForallPred ::
        forall {a :: Type} {eqv :: a -> a -> Type} {i :: Type} {j :: Type} {okI :: i -> Type} {f :: i -> j -> Type} {phi :: TPred (RTPred a) i} {y :: j} {r :: a}.
        (forall {x :: i}. okI x -> f x y -> SatPred a eqv (phi x) r) ->
        PForallPred a eqv i j okI f phi y r

-- | Graph relation of universal quantification in @P_A@.
type PForallGraph ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) j ->
    Type
data PForallGraph a eqv i j okI okJ f phi psi where
    MkPForallGraph ::
        forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
        PForallGraph a eqv i j okI okJ f phi (PForallPred a eqv i j okI f phi)

-- | Generic predicate @tr(S) = S@ on @Prop = RTPred a@.
data PTrPred (a :: Type) (p :: RTPred a) (r :: a) where
    MkPTrPred :: forall {a :: Type} {p :: RTPred a} {r :: a}. p r -> PTrPred a p r

-- ---------------------------------------------------------------------------
-- 2. Fiber Heyting prealgebra and PCA realizability tripos
-- ---------------------------------------------------------------------------

-- | Construct the fiber Heyting prealgebra of @P_A@ over @(i, okI)@.
realizabilityHeytingPreorder ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    HeytingPreorder
        (TPred (RTPred a) i)
        (AllOk (TPred (RTPred a) i))
        (PEntails a app eqv i okI)
        (PMeetGraph a app k s eqv i okI)
        (PImpGraph a app eqv i okI)
realizabilityHeytingPreorder k s ca =
    case mkPairOps k s ca of
        po@(MkPairOps poId lId poFst lFst poSnd lSnd poPair p1L p2L) ->
            MkHeytingPreorder
                { hpRefl = \_ ->
                    MkPEntails
                        poId
                        ( \_ r hr -> case caApply ca poId r of
                            Reveal ir Refl -> satPredSat ca ir r (lId r) hr
                        )
                , hpTrans = \(MkPEntails ef hf) (MkPEntails eg hg) ->
                    case mkCompC k s ca eg ef of
                        MkCompC c lawC ->
                            MkPEntails
                                c
                                ( \ox r hr -> case caApply ca ef r of
                                    Reveal efr Refl -> case caApply ca eg efr of
                                        Reveal egefr Refl -> case caApply ca c r of
                                            Reveal cr Refl ->
                                                satPredSat ca cr egefr (lawC r) (hg ox efr (hf ox r hr))
                                )
                , hpTop =
                    MkSomeTop @(PTopPred a i)
                        MkAllOk
                        ( MkIsTop
                            ( \_ ->
                                MkPEntails
                                    poId
                                    ( \_ r _ -> case caApply ca poId r of
                                        Reveal ir Refl -> satPredIntro ca ir MkPTopPred
                                    )
                            )
                        )
                , hpBot =
                    MkSomeBot @(PBotPred a i)
                        MkAllOk
                        ( MkIsBot
                            ( \_ ->
                                MkPEntails
                                    poId
                                    (\_ _ (MkSatPred _ _ b) -> case b of {})
                            )
                        )
                , hpMeet = \ @p @q _ _ ->
                    MkSomeMeet @(PMeetPred a @m app k s eqv i p q)
                        MkAllOk
                        (MkPMeetGraph @a @app @k @s @eqv @i @okI @p @q)
                        ( MkIsMeet
                            ( MkPEntails
                                poFst
                                ( \_ r (MkSatPred r' eRR' (MkPMeetPred hp _)) ->
                                    case caApply ca poFst r of
                                        Reveal fr Refl -> case caApply ca r' k of
                                            Reveal p1r' Refl ->
                                                satPredSat ca fr p1r' (caTrans ca (lFst r) (p1Eq k ca r r' eRR')) hp
                                )
                            )
                            ( MkPEntails
                                poSnd
                                ( \_ r (MkSatPred r' eRR' (MkPMeetPred _ hq)) ->
                                    case kiComb k s ca of
                                        Reveal ki Refl -> case caApply ca poSnd r of
                                            Reveal sr Refl -> case caApply ca r' ki of
                                                Reveal p2r' Refl ->
                                                    satPredSat ca sr p2r' (caTrans ca (lSnd r) (p2Eq k s ca r r' eRR')) hq
                                )
                            )
                            ( \_ (MkPEntails e1 h1) (MkPEntails e2 h2) ->
                                case mkFork1C k s ca po e1 e2 of
                                    MkFork1C c lc1 lc2 ->
                                        MkPEntails
                                            c
                                            ( \ox r hz -> case caApply ca c r of
                                                Reveal cr Refl -> case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca cr k of
                                                        Reveal p1cr Refl -> case caApply ca cr ki of
                                                            Reveal p2cr Refl -> case caApply ca e1 r of
                                                                Reveal e1r Refl -> case caApply ca e2 r of
                                                                    Reveal e2r Refl ->
                                                                        satPredIntro
                                                                            ca
                                                                            cr
                                                                            ( MkPMeetPred
                                                                                (satPredSat ca p1cr e1r (lc1 r) (h1 ox r hz))
                                                                                (satPredSat ca p2cr e2r (lc2 r) (h2 ox r hz))
                                                                            )
                                            )
                            )
                        )
                , hpMeetSpec = \MkPMeetGraph ->
                    MkIsMeet
                        ( MkPEntails
                            poFst
                            ( \_ r (MkSatPred r' eRR' (MkPMeetPred hp _)) ->
                                case caApply ca poFst r of
                                    Reveal fr Refl -> case caApply ca r' k of
                                        Reveal p1r' Refl ->
                                            satPredSat ca fr p1r' (caTrans ca (lFst r) (p1Eq k ca r r' eRR')) hp
                            )
                        )
                        ( MkPEntails
                            poSnd
                            ( \_ r (MkSatPred r' eRR' (MkPMeetPred _ hq)) ->
                                case kiComb k s ca of
                                    Reveal ki Refl -> case caApply ca poSnd r of
                                        Reveal sr Refl -> case caApply ca r' ki of
                                            Reveal p2r' Refl ->
                                                satPredSat ca sr p2r' (caTrans ca (lSnd r) (p2Eq k s ca r r' eRR')) hq
                            )
                        )
                        ( \_ (MkPEntails e1 h1) (MkPEntails e2 h2) ->
                            case mkFork1C k s ca po e1 e2 of
                                MkFork1C c lc1 lc2 ->
                                    MkPEntails
                                        c
                                        ( \ox r hz -> case caApply ca c r of
                                            Reveal cr Refl -> case kiComb k s ca of
                                                Reveal ki Refl -> case caApply ca cr k of
                                                    Reveal p1cr Refl -> case caApply ca cr ki of
                                                        Reveal p2cr Refl -> case caApply ca e1 r of
                                                            Reveal e1r Refl -> case caApply ca e2 r of
                                                                Reveal e2r Refl ->
                                                                    satPredIntro
                                                                        ca
                                                                        cr
                                                                        ( MkPMeetPred
                                                                            (satPredSat ca p1cr e1r (lc1 r) (h1 ox r hz))
                                                                            (satPredSat ca p2cr e2r (lc2 r) (h2 ox r hz))
                                                                        )
                                        )
                        )
                , hpJoin = \ @p @q _ _ ->
                    MkSomeJoin @(PJoinPred a @m app k s eqv i p q)
                        MkAllOk
                        ( MkIsJoin
                            ( case caApply ca poPair k of
                                Reveal inL Refl ->
                                    MkPEntails
                                        inL
                                        ( \_ r hp -> case caApply ca inL r of
                                            Reveal inLr Refl -> case kiComb k s ca of
                                                Reveal ki Refl -> case caApply ca inLr ki of
                                                    Reveal p2inLr Refl ->
                                                        satPredIntro
                                                            ca
                                                            inLr
                                                            (MkPJoinL (p1L k r) (satPredSat ca p2inLr r (p2L k r) hp))
                                        )
                            )
                            ( case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca poPair ki of
                                    Reveal inR Refl ->
                                        MkPEntails
                                            inR
                                            ( \_ r hq -> case caApply ca inR r of
                                                Reveal inRr Refl -> case caApply ca inRr ki of
                                                    Reveal p2inRr Refl ->
                                                        satPredIntro
                                                            ca
                                                            inRr
                                                            (MkPJoinR (p1L ki r) (satPredSat ca p2inRr r (p2L ki r) hq))
                                            )
                            )
                            ( \_ (MkPEntails e1 h1) (MkPEntails e2 h2) ->
                                case mkConstC k ca e1 of
                                    MkConstC ke1 lKe1 -> case mkConstC k ca e2 of
                                        MkConstC ke2 lKe2 -> case mkS1C s ca poFst ke1 of
                                            MkS1C c1 lC1 -> case mkS1C s ca c1 ke2 of
                                                MkS1C c2 lC2 -> case mkS1C s ca c2 poSnd of
                                                    MkS1C c lC ->
                                                        MkPEntails
                                                            c
                                                            ( \ox r (MkSatPred r' eRR' hj) ->
                                                                case kiComb k s ca of
                                                                    Reveal ki Refl -> case caApply ca c r of
                                                                        Reveal cr Refl -> case caApply ca poSnd r of
                                                                            Reveal sndr Refl -> case caApply ca ke1 r of
                                                                                Reveal ke1r Refl -> case caApply ca ke2 r of
                                                                                    Reveal ke2r Refl -> case caApply ca r' k of
                                                                                        Reveal p1r' Refl -> case caApply ca r' ki of
                                                                                            Reveal p2r' Refl -> case caApply ca p1r' e1 of
                                                                                                Reveal t1 Refl -> case caApply ca t1 e2 of
                                                                                                    Reveal t2 Refl ->
                                                                                                        let eFst = caTrans ca (lFst r) (p1Eq k ca r r' eRR')
                                                                                                            eSnd = caTrans ca (lSnd r) (p2Eq k s ca r r' eRR')
                                                                                                            eC1 = caTrans ca (lC1 r) (caTrans ca (caAppL ca ke1r eFst) (caAppR ca p1r' (lKe1 r)))
                                                                                                            eC2 = caTrans ca (lC2 r) (caTrans ca (caAppL ca ke2r eC1) (caAppR ca t1 (lKe2 r)))
                                                                                                            eCR = caTrans ca (lC r) (caTrans ca (caAppL ca sndr eC2) (caAppR ca t2 eSnd))
                                                                                                         in case hj of
                                                                                                                MkPJoinL tagL hp ->
                                                                                                                    case caApply ca e1 p2r' of
                                                                                                                        Reveal e1p2 Refl ->
                                                                                                                            let eSel = caTrans ca (caAppL ca e2 (caAppL ca e1 tagL)) (caK ca @e2 e1)
                                                                                                                             in satPredSat ca cr e1p2 (caTrans ca eCR (caAppL ca p2r' eSel)) (h1 ox p2r' hp)
                                                                                                                MkPJoinR tagR hq ->
                                                                                                                    case iComb k s ca of
                                                                                                                        Reveal ic0 Refl -> case caApply ca e2 p2r' of
                                                                                                                            Reveal e2p2 Refl ->
                                                                                                                                let eSel =
                                                                                                                                        caTrans
                                                                                                                                            ca
                                                                                                                                            (caAppL ca e2 (caAppL ca e1 tagR))
                                                                                                                                            (caTrans ca (caAppL ca e2 (caK ca @e1 ic0)) (iCombLaw k ca e2))
                                                                                                                                 in satPredSat ca cr e2p2 (caTrans ca eCR (caAppL ca p2r' eSel)) (h2 ox p2r' hq)
                                                            )
                            )
                        )
                , hpImp = \ @p @q _ _ ->
                    MkSomeImp @(PImpPred a @m app eqv i p q) MkAllOk (MkPImpGraph @a @app @eqv @i @okI @p @q)
                , hpImpSpec = \MkPImpGraph ->
                    MkIsImp
                        ( \_ (MkPEntails eh hh) (MkPEntails ep hp) ->
                            case mkS1C s ca eh ep of
                                MkS1C c lC ->
                                    MkPEntails
                                        c
                                        ( \ox r hz -> case caApply ca c r of
                                            Reveal cr Refl -> case caApply ca ep r of
                                                Reveal epr Refl -> case hh ox r hz of
                                                    MkSatPred h' eHh' (MkPImpPred fn) ->
                                                        case caApply ca h' epr of
                                                            Reveal h'epr Refl ->
                                                                satPredSat
                                                                    ca
                                                                    cr
                                                                    h'epr
                                                                    (caTrans ca (lC r) (caAppL ca epr eHh'))
                                                                    (fn epr (hp ox r hz))
                                        )
                        )
                        ( \_ _ MkPMeetGraph (MkPEntails em hm) ->
                            case mkB2C k s ca em poPair of
                                MkB2C c lC ->
                                    MkPEntails
                                        c
                                        ( \ox r hz -> case caApply ca c r of
                                            Reveal cr Refl ->
                                                satPredIntro
                                                    ca
                                                    cr
                                                    ( MkPImpPred
                                                        ( \u hu -> case caApply ca poPair r of
                                                            Reveal pr1 Refl -> case caApply ca pr1 u of
                                                                Reveal pru Refl -> case kiComb k s ca of
                                                                    Reveal ki Refl -> case caApply ca pru k of
                                                                        Reveal p1pru Refl -> case caApply ca pru ki of
                                                                            Reveal p2pru Refl -> case caApply ca em pru of
                                                                                Reveal empru Refl -> case caApply ca cr u of
                                                                                    Reveal cru Refl ->
                                                                                        satPredSat
                                                                                            ca
                                                                                            cru
                                                                                            empru
                                                                                            (lC r u)
                                                                                            ( hm
                                                                                                ox
                                                                                                pru
                                                                                                ( satPredIntro
                                                                                                    ca
                                                                                                    pru
                                                                                                    ( MkPMeetPred
                                                                                                        (satPredSat ca p1pru r (p1L r u) hz)
                                                                                                        (satPredSat ca p2pru u (p2L r u) hu)
                                                                                                    )
                                                                                                )
                                                                                            )
                                                        )
                                                    )
                                        )
                        )
                }

-- | Construct the PCA realizability tripos @P_A@ for any 'IsCombinatoryAlgebra'.
realizabilityTripos ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Tripos
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PImpGraph a app eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        (PForallGraph a eqv)
        (PTrPred a)
realizabilityTripos k s ca =
    case mkIdC k s ca of
        MkIdC ic lId -> case mkPairOps k s ca of
            po@(MkPairOps _ _ poFst lFst poSnd lSnd _ _ _) ->
                MkTripos
                    { trFiber = \ @i @okI -> realizabilityHeytingPreorder @a @app @eqv @i @okI k s ca
                    , trReidxTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkPReidxGraph @a @eqv @i @j @okI @okJ @f @phi)
                    , trReidxMono = \sf MkPReidxGraph MkPReidxGraph (MkPEntails e h) ->
                        MkPEntails
                            e
                            ( \ox r (MkSatPred r' eRR' (MkPReidxPred fxy py)) ->
                                case caApply ca e r of
                                    Reveal er Refl -> case caApply ca e r' of
                                        Reveal er' Refl ->
                                            satPredSat
                                                ca
                                                er
                                                er'
                                                (caAppR ca e eRR')
                                                (satPredIntro ca er' (MkPReidxPred fxy (h (sfCodOk sf ox fxy) r' py)))
                            )
                    , trReidxId = \MkPReidxGraph ->
                        MkPreEquiv
                            ( MkPEntails
                                ic
                                ( \_ r (MkSatPred r' eRR' (MkPReidxPred MkIdRel px)) ->
                                    case caApply ca ic r of
                                        Reveal ir Refl -> satPredSat ca ir r' (caTrans ca (lId r) eRR') px
                                )
                            )
                            ( MkPEntails
                                ic
                                ( \_ r px -> case caApply ca ic r of
                                    Reveal ir Refl -> satPredIntro ca ir (MkPReidxPred MkIdRel (satPredSat ca ir r (lId r) px))
                                )
                            )
                    , trReidxComp = \_ _ MkPReidxGraph MkPReidxGraph MkPReidxGraph ->
                        MkPreEquiv
                            ( MkPEntails
                                ic
                                ( \_ r (MkSatPred r' eRR' (MkPReidxPred (MkTriCompRel fxy gyz) pz)) ->
                                    case caApply ca ic r of
                                        Reveal ir Refl ->
                                            satPredIntro
                                                ca
                                                ir
                                                ( MkPReidxPred
                                                    fxy
                                                    (satPredIntro ca ir (MkPReidxPred gyz (satPredSat ca ir r' (caTrans ca (lId r) eRR') pz)))
                                                )
                                )
                            )
                            ( MkPEntails
                                ic
                                ( \_ r (MkSatPred _ eR1 (MkPReidxPred fxy (MkSatPred r2 e12 (MkPReidxPred gyz pz)))) ->
                                    case caApply ca ic r of
                                        Reveal ir Refl ->
                                            satPredIntro
                                                ca
                                                ir
                                                (MkPReidxPred (MkTriCompRel fxy gyz) (satPredSat ca ir r2 (caTrans ca (lId r) (caTrans ca eR1 e12)) pz))
                                )
                            )
                    , trReidxPreservesImp = \sf (MkIsImp eImp iImp) (MkPReidxGraph @_ @_ @i @j @okI @okJ @f @p) MkPReidxGraph (MkPReidxGraph @_ @_ @_ @_ @_ @_ @_ @h) ->
                        MkIsImp
                            ( \_ (MkPEntails ezh hzh) (MkPEntails ezp hzp) ->
                                let projL :: PEntails a app eqv j okJ (PMeetPred a @m app k s eqv j h p) h
                                    projL =
                                        MkPEntails
                                            poFst
                                            ( \_ r (MkSatPred r' eRR' (MkPMeetPred hp' _)) ->
                                                case caApply ca poFst r of
                                                    Reveal fr Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl ->
                                                            satPredSat ca fr p1r' (caTrans ca (lFst r) (p1Eq k ca r r' eRR')) hp'
                                            )
                                    projR :: PEntails a app eqv j okJ (PMeetPred a @m app k s eqv j h p) p
                                    projR =
                                        MkPEntails
                                            poSnd
                                            ( \_ r (MkSatPred r' eRR' (MkPMeetPred _ hq')) ->
                                                case kiComb k s ca of
                                                    Reveal ki Refl -> case caApply ca poSnd r of
                                                        Reveal sr Refl -> case caApply ca r' ki of
                                                            Reveal p2r' Refl ->
                                                                satPredSat ca sr p2r' (caTrans ca (lSnd r) (p2Eq k s ca r r' eRR')) hq'
                                            )
                                 in case eImp MkAllOk projL projR of
                                        MkPEntails eJ hJ -> case mkFork1C k s ca po ezh ezp of
                                            MkFork1C fk lFk1 lFk2 -> case mkCompC k s ca eJ fk of
                                                MkCompC c lC ->
                                                    MkPEntails
                                                        c
                                                        ( \ox r hz -> case caApply ca c r of
                                                            Reveal cr Refl -> case caApply ca fk r of
                                                                Reveal fkr Refl -> case kiComb k s ca of
                                                                    Reveal ki Refl -> case caApply ca fkr k of
                                                                        Reveal p1fk Refl -> case caApply ca fkr ki of
                                                                            Reveal p2fk Refl -> case caApply ca eJ fkr of
                                                                                Reveal eJfkr Refl -> case (hzh ox r hz, hzp ox r hz) of
                                                                                    (MkSatPred r1 e1 (MkPReidxPred fxy1 hy1), MkSatPred r2 e2 (MkPReidxPred fxy2 py2)) ->
                                                                                        case sfFun sf ox fxy1 fxy2 of
                                                                                            Refl ->
                                                                                                let satH = satPredSat ca p1fk r1 (caTrans ca (lFk1 r) e1) hy1
                                                                                                    satP = satPredSat ca p2fk r2 (caTrans ca (lFk2 r) e2) py2
                                                                                                    satQ = hJ (sfCodOk sf ox fxy1) fkr (satPredIntro ca fkr (MkPMeetPred satH satP))
                                                                                                 in satPredIntro ca cr (MkPReidxPred fxy1 (satPredSat ca cr eJfkr (lC r) satQ))
                                                        )
                            )
                            ( \ @z _ _ MkPMeetGraph (MkPEntails em hm) ->
                                case iImp
                                    @(PExistsPred a eqv i j okI f z)
                                    MkAllOk
                                    MkAllOk
                                    (MkPMeetGraph @a @app @k @s @eqv @j @okJ @(PExistsPred a eqv i j okI f z) @p)
                                    ( MkPEntails
                                        em
                                        ( \_ r (MkSatPred r' eRR' (MkPMeetPred (MkSatPred u1 eU1 (MkPExistsPred ox' fx'y' hz')) hp')) ->
                                            case kiComb k s ca of
                                                Reveal ki Refl -> case caApply ca em r of
                                                    Reveal emr Refl -> case caApply ca r' k of
                                                        Reveal p1r' Refl -> case caApply ca r' ki of
                                                            Reveal p2r' Refl ->
                                                                let satZ = satPredSat ca p1r' u1 eU1 hz'
                                                                    satFP = satPredIntro ca p2r' (MkPReidxPred fx'y' hp')
                                                                 in case hm ox' r' (satPredIntro ca r' (MkPMeetPred satZ satFP)) of
                                                                        MkSatPred v eV (MkPReidxPred fx'y'' qy'') ->
                                                                            case sfFun sf ox' fx'y' fx'y'' of
                                                                                Refl -> satPredSat ca emr v (caTrans ca (caAppR ca em eRR') eV) qy''
                                        )
                                    ) of
                                    MkPEntails eToH hToH ->
                                        MkPEntails
                                            eToH
                                            ( \ox r hz -> case sfTotal sf ox of
                                                MkSomeRelOut oy fxy -> case caApply ca eToH r of
                                                    Reveal er Refl ->
                                                        satPredIntro ca er (MkPReidxPred fxy (hToH oy r (satPredIntro ca r (MkPExistsPred ox fxy hz))))
                                            )
                            )
                    , trExistsTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkPExistsGraph @a @eqv @i @j @okI @okJ @f @phi)
                    , trExistsAdjFwd = \sf MkPExistsGraph MkPReidxGraph (MkPEntails e h) ->
                        MkPEntails
                            e
                            ( \ox r px -> case sfTotal sf ox of
                                MkSomeRelOut oy fxy -> case caApply ca e r of
                                    Reveal er Refl ->
                                        satPredIntro ca er (MkPReidxPred fxy (h oy r (satPredIntro ca r (MkPExistsPred ox fxy px))))
                            )
                    , trExistsAdjBwd = \sf MkPExistsGraph MkPReidxGraph (MkPEntails e h) ->
                        MkPEntails
                            e
                            ( \_ r (MkSatPred r' eRR' (MkPExistsPred ox fxy px)) ->
                                case caApply ca e r of
                                    Reveal er Refl -> case h ox r' px of
                                        MkSatPred v eV (MkPReidxPred fxy' py) ->
                                            case sfFun sf ox fxy fxy' of
                                                Refl -> satPredSat ca er v (caTrans ca (caAppR ca e eRR') eV) py
                            )
                    , trForallTot = \ @i @j @okI @okJ @f @phi _ -> MkSomeTriposPred (MkPForallGraph @a @eqv @i @j @okI @okJ @f @phi)
                    , trForallAdjFwd = \sf MkPForallGraph MkPReidxGraph (MkPEntails e h) ->
                        MkPEntails
                            e
                            ( \ox r (MkSatPred r' eRR' (MkPReidxPred fxy py)) ->
                                case caApply ca e r of
                                    Reveal er Refl -> case h (sfCodOk sf ox fxy) r' py of
                                        MkSatPred v eV (MkPForallPred fn) ->
                                            satPredSat ca er v (caTrans ca (caAppR ca e eRR') eV) (fn ox fxy)
                            )
                    , trForallAdjBwd = \_ MkPForallGraph MkPReidxGraph (MkPEntails e h) ->
                        MkPEntails
                            e
                            ( \_ r py -> case caApply ca e r of
                                Reveal er Refl ->
                                    satPredIntro
                                        ca
                                        er
                                        (MkPForallPred (\ox fxy -> h ox r (satPredIntro ca r (MkPReidxPred fxy py))))
                            )
                    , trBCExists = \pb MkPReidxGraph MkPExistsGraph MkPExistsGraph MkPReidxGraph ->
                        MkPreEquiv
                            ( MkPEntails
                                ic
                                ( \ob r (MkSatPred _ e1 (MkPExistsPred op p2pb (MkSatPred r2 e2 (MkPReidxPred p1pa pa)))) ->
                                    let oa = sfCodOk (spP1 pb) op p1pa
                                     in case (sfTotal (spF pb) oa, sfTotal (spG pb) ob) of
                                            (MkSomeRelOut _ fac, MkSomeRelOut _ gbc) ->
                                                case spComm pb op p1pa p2pb fac gbc of
                                                    Refl -> case caApply ca ic r of
                                                        Reveal ir Refl ->
                                                            satPredIntro
                                                                ca
                                                                ir
                                                                ( MkPReidxPred
                                                                    gbc
                                                                    ( satPredIntro
                                                                        ca
                                                                        ir
                                                                        (MkPExistsPred oa fac (satPredSat ca ir r2 (caTrans ca (lId r) (caTrans ca e1 e2)) pa))
                                                                    )
                                                                )
                                )
                            )
                            ( MkPEntails
                                ic
                                ( \ob r (MkSatPred _ e1 (MkPReidxPred gbc (MkSatPred r2 e2 (MkPExistsPred oa fac pa)))) ->
                                    case spFill pb oa ob fac gbc of
                                        MkSomePbWitness op p1pa p2pb -> case caApply ca ic r of
                                            Reveal ir Refl ->
                                                satPredIntro
                                                    ca
                                                    ir
                                                    ( MkPExistsPred
                                                        op
                                                        p2pb
                                                        ( satPredIntro
                                                            ca
                                                            ir
                                                            (MkPReidxPred p1pa (satPredSat ca ir r2 (caTrans ca (lId r) (caTrans ca e1 e2)) pa))
                                                        )
                                                    )
                                )
                            )
                    , trBCForall = \pb MkPReidxGraph MkPForallGraph MkPForallGraph MkPReidxGraph ->
                        MkPreEquiv
                            ( MkPEntails
                                ic
                                ( \_ r (MkSatPred _ e1 (MkPReidxPred gbc (MkSatPred r2 e2 (MkPForallPred fn)))) ->
                                    case caApply ca ic r of
                                        Reveal ir Refl ->
                                            satPredIntro
                                                ca
                                                ir
                                                ( MkPForallPred
                                                    ( \op p2pb -> case sfTotal (spP1 pb) op of
                                                        MkSomeRelOut oa p1pa -> case sfTotal (spF pb) oa of
                                                            MkSomeRelOut _ fac -> case spComm pb op p1pa p2pb fac gbc of
                                                                Refl ->
                                                                    satPredIntro
                                                                        ca
                                                                        ir
                                                                        (MkPReidxPred p1pa (satPredSat ca ir r2 (caTrans ca (lId r) (caTrans ca e1 e2)) (fn oa fac)))
                                                    )
                                                )
                                )
                            )
                            ( MkPEntails
                                ic
                                ( \ob r (MkSatPred _ e1 (MkPForallPred fn)) ->
                                    case sfTotal (spG pb) ob of
                                        MkSomeRelOut _ gbc -> case caApply ca ic r of
                                            Reveal ir Refl ->
                                                satPredIntro
                                                    ca
                                                    ir
                                                    ( MkPReidxPred
                                                        gbc
                                                        ( satPredIntro
                                                            ca
                                                            ir
                                                            ( MkPForallPred
                                                                ( \oa fac -> case spFill pb oa ob fac gbc of
                                                                    MkSomePbWitness op p1pa p2pb -> case fn op p2pb of
                                                                        MkSatPred r2 e2 (MkPReidxPred p1pa' pa') ->
                                                                            case sfFun (spP1 pb) op p1pa p1pa' of
                                                                                Refl -> satPredSat ca ir r2 (caTrans ca (lId r) (caTrans ca e1 e2)) pa'
                                                                )
                                                            )
                                                        )
                                                    )
                                )
                            )
                    , trGeneric = \MkPReidxGraph ->
                        MkPreEquiv
                            ( MkPEntails
                                ic
                                ( \_ r (MkSatPred _ e1 (MkPReidxPred MkChiRel (MkSatPred r2 e2 (MkPTrPred px)))) ->
                                    MkSatPred r2 (caTrans ca (lId r) (caTrans ca e1 e2)) px
                                )
                            )
                            ( MkPEntails
                                ic
                                ( \_ r (MkSatPred r1 e1 px) ->
                                    case caApply ca ic r of
                                        Reveal ir Refl ->
                                            satPredIntro ca ir (MkPReidxPred MkChiRel (MkSatPred r1 (caTrans ca (lId r) e1) (MkPTrPred px)))
                                )
                            )
                    }

-- ---------------------------------------------------------------------------
-- 3. Concrete PCA realizability tripos instances
-- ---------------------------------------------------------------------------

-- | Realizability tripos over the combinator term model ('CombTerm').
combTermTripos ::
    Tripos
        (RTPred CombTerm)
        (PEntails CombTerm CApp CombConv)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) CombConv)
        (PImpGraph CombTerm CApp CombConv)
        (PReidxGraph CombTerm CombConv)
        (PExistsGraph CombTerm CombConv)
        (PForallGraph CombTerm CombConv)
        (PTrPred CombTerm)
combTermTripos = realizabilityTripos (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Realizability tripos over the @{S, K}@ combinatory algebra ('SKEq').
skTripos ::
    Tripos
        (RTPred CombTerm)
        (PEntails CombTerm CApp SKEq)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) SKEq)
        (PImpGraph CombTerm CApp SKEq)
        (PReidxGraph CombTerm SKEq)
        (PExistsGraph CombTerm SKEq)
        (PForallGraph CombTerm SKEq)
        (PTrPred CombTerm)
skTripos = realizabilityTripos (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Realizability tripos over Barker's Iota combinatory algebra ('IotaTerm').
iotaTripos ::
    Tripos
        (RTPred IotaTerm)
        (PEntails IotaTerm IApp (Conv IotaStep))
        (PMeetGraph IotaTerm IApp (iotaOp CK) (iotaOp CS) (Conv IotaStep))
        (PImpGraph IotaTerm IApp (Conv IotaStep))
        (PReidxGraph IotaTerm (Conv IotaStep))
        (PExistsGraph IotaTerm (Conv IotaStep))
        (PForallGraph IotaTerm (Conv IotaStep))
        (PTrPred IotaTerm)
iotaTripos = realizabilityTripos (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

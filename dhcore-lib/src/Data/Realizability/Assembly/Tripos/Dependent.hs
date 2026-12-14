{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Unifying bridge connecting the locally cartesian closed category of
assemblies @Asm(A)@ ("Data.Realizability.Assembly.LCCC.Dependent") and its
subobject Heyting hyperdoctrine ("Data.Realizability.Assembly.RegSub.Dependent")
directly to general constructive Heyting prealgebras, triposes, topoi, and
LCCCs ("Data.Category.Tripos.Dependent", "Data.Realizability.Tripos.Dependent",
"Data.Realizability.Tripos.Topos.Dependent", "Data.Category.Tripos.LCCC.Dependent")
and to geometric morphisms between realizability topoi
("Data.Realizability.Topos.Geometric.Dependent").

Includes:

  * Exact 'HeytingPreorder' instances on @Sub_(Asm(A))(X)@ for every assembly
    @X@ ('asmSubHeytingPreorder'), packaged with 'AsmLCCC' into
    'AsmRegSubHyperdoctrine' and 'AsmRegularLCCC' ('asmRegSubHyperdoctrine',
    'asmRegularLCCC').
  * Domain-witnessed codiscrete assemblies @nabla(I, okI)@ ('CodiscOkReal',
    'codiscOkAsmSet', 'codiscOkAsmMor') yielding a literal 'Tripos' instance
    @Sub_(Asm(A)) . nabla@ ('asmCodiscSubTripos') built directly from
    'SubEntails', 'SubAnd', 'SubOr', 'SubImp', 'SubReidx', 'SubExists', and
    'SubForall'.
  * Full tripos equivalence @Sub_(Asm(A)) . nabla ~= P_A@
    ('asmSubTriposEquivPA') proving order isomorphism ('pEntailsToSubOk',
    'subOkToPEntails'), compatibility with 'PAEntails' and 'CodiscReal', and
    bi-entailment for every Heyting connective, reindexing, and quantifier.
  * Power-set currying ('asmSubPowerCarrier'), elementary topos
    @Set[Sub_(Asm(A)) . nabla]@ ('asmSubTriposTopos'), LCCC structure
    ('asmSubTriposLCCC'), strict categorical isomorphism
    @Set[Sub_(Asm(A)) . nabla] ~= Set[P_A]@ ('asmSubToPAObj', 'paToAsmSubObj',
    'asmSubToPAMor', 'paToAsmSubMor'), and assembly embeddings
    @Asm(A) -> RT(A) ~= Set[P_A] ~= Set[Sub_(Asm(A)) . nabla]@
    ('asmSetToTriObj', 'asmSetToAsmSubTriObj').
  * Transport of @RT(A)@ isomorphisms and geometric morphisms
    @RT(B) -> RT(A)@ directly onto @Set[P_B] -> Set[P_A]@ ('rtIsoToTriIso',
    'TriposGeomBridge', 'rtGeomToTriposBridge', 'skLoweringTriposGeomBridge',
    'skLoweringTriposDirIso').
  * Concrete instantiations across the combinator term model ('CombTerm'),
    the @{S, K}@ algebra, and Barker's Iota calculus.

See Note [Asm(A) subobject hyperdoctrine and codiscrete tripos] and
Note [Strict isomorphism Set[Sub_(Asm(A)) . nabla] ~= Set[P_A] ~= RT(A)].
-}
module Data.Realizability.Assembly.Tripos.Dependent (
    -- * Fiber Heyting prealgebra, Asm(A) hyperdoctrine, and regular LCCC
    SubMeetGraph (..),
    SubImpGraph (..),
    asmSubHeytingPreorder,
    subEquivToPreEquiv,
    preEquivToSubEquiv,
    subReidxPreservesIsImp,
    AsmRegSubHyperdoctrine (..),
    asmRegSubHyperdoctrine,
    AsmRegularLCCC (..),
    arlLCCC,
    arlSubDoctrine,
    asmRegularLCCC,

    -- * Domain-witnessed codiscrete assemblies and exact Tripos Sub_(Asm(A)) . nabla
    CodiscOkReal (..),
    codiscOkAsmSet,
    codiscOkAsmMor,
    SubOkEnt (..),
    SubOkMeetGraph (..),
    SubOkImpGraph (..),
    SubOkReidxGraph (..),
    SubOkExistsGraph (..),
    SubOkForallGraph (..),
    asmCodiscSubHeytingPreorder,
    asmCodiscReidxId,
    asmCodiscReidxComp,
    asmCodiscBCExists,
    asmCodiscBCForall,
    asmCodiscGeneric,
    asmCodiscSubTripos,

    -- * Exact Tripos equivalence Sub_(Asm(A)) . nabla ~= P_A
    pEntailsToSubOk,
    subOkToPEntails,
    paEntailsToPEntails,
    pEntailsToPAEntails,
    codiscSubToSubOk,
    subOkToCodiscSub,
    asmSubTopEquivPA,
    asmSubBotEquivPA,
    asmSubMeetEquivPA,
    asmSubJoinEquivPA,
    asmSubImpEquivPA,
    asmSubReidxEquivPA,
    asmSubExistsEquivPA,
    asmSubForallEquivPA,
    TriposEquivAsmPA (..),
    asmSubTriposEquivPA,

    -- * Set[Sub_(Asm(A)) . nabla] topos, LCCC, and isomorphism with Set[P_A] ~= RT(A)
    asmSubPowerCarrier,
    asmSubTriposTopos,
    asmSubTriposLCCC,
    asmSubToPAObj,
    paToAsmSubObj,
    asmSubToPAMor,
    paToAsmSubMor,
    asmSubToPAPreservesEq,
    paToAsmSubPreservesEq,
    asmSubToPAPreservesId,
    paToAsmSubPreservesId,
    asmSubToPAPreservesComp,
    paToAsmSubPreservesComp,
    asmSetToTriObj,
    asmSetToAsmSubTriObj,

    -- * Lifting RT(B) -> RT(A) geometric morphisms to Set[P_B] -> Set[P_A]
    rtIsoToTriIso,
    TriposGeomBridge (..),
    rtGeomToTriposBridge,
    skLoweringTriposGeomBridge,
    skLoweringTriposDirIso,

    -- * Concrete instances for CombTerm, {S, K}, and Barker's Iota
    combTermAsmRegularLCCC,
    combTermAsmRegSubHyperdoctrine,
    combTermAsmCodiscSubTripos,
    combTermAsmSubTriposEquivPA,
    combTermAsmSubTriposTopos,
    combTermAsmSubTriposLCCC,
    skAsmRegularLCCC,
    skAsmRegSubHyperdoctrine,
    skAsmCodiscSubTripos,
    skAsmSubTriposEquivPA,
    skAsmSubTriposTopos,
    skAsmSubTriposLCCC,
    iotaAsmRegularLCCC,
    iotaAsmRegSubHyperdoctrine,
    iotaAsmCodiscSubTripos,
    iotaAsmSubTriposEquivPA,
    iotaAsmSubTriposTopos,
    iotaAsmSubTriposLCCC,
) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (..))
import Data.Algebra.Combinatory.Iota.Dependent (iotaIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Lowering.Dependent (SKEq, skIsCombinatoryAlgebra)
import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Tripos.Dependent (
    AllOk (..),
    ChiRel (..),
    EvalPredRel (..),
    HeytingPreorder (..),
    IdRel (..),
    IsBot (..),
    IsImp (..),
    IsJoin (..),
    IsMeet (..),
    IsTop (..),
    PairOk (..),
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
    TriPair (..),
    Tripos (..),
    fstSetFun,
    preEquivSym,
    preEquivTrans,
 )
import Data.Category.Tripos.LCCC.Dependent (TriposLCCC, triposToLCCC)
import Data.Category.Tripos.Topos.Dependent (
    HasPowerCarrier (..),
    PairMapRel (..),
    Proj12Rel (..),
    Proj13Rel (..),
    Proj23Rel (..),
    TriCompSpec (..),
    TriMor (..),
    TriMorEq,
    TriObj (..),
    TriTriple (..),
    TripleOk (..),
    TriposTopos,
    proj13SetFun,
    triposToTopos,
 )
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Combinator.Iota.Dependent (IotaTerm (..), iotaOp)
import Data.Combinator.Iota.Properties.Dependent (IotaStep)
import Data.Kind (Type)
import Data.Realizability.Assembly.Dependent (apply2)
import Data.Realizability.Assembly.LCCC.Dependent (
    AsmCompGr (..),
    AsmLCCC (..),
    AsmPbEq (..),
    AsmPbFstGr (..),
    AsmPbReal (..),
    AsmPbSndGr (..),
    AsmPiEq (..),
    AsmPiProjGr (..),
    AsmPiReal (..),
    AsmSecRel,
    AsmSet (..),
    AsmSetMor (..),
    AsmSetMorEq (..),
    AsmSetToRTEq (..),
    AsmSliceIso (..),
    SomeAsmVal (..),
    asmIsLCCC,
    asmSetToRTObj,
 )
import Data.Realizability.Assembly.RegSub.Dependent (
    AsmEqualizerPred (..),
    AsmImPred (..),
    AsmPred,
    AsmRegEpiWitness (..),
    AsmSubReal (..),
    CodiscReal (..),
    ForallToPiGr (..),
    IsRegMonoPred (..),
    PAEntails (..),
    PiToForallGr (..),
    SatAsmPred (..),
    SubAnd (..),
    SubBot,
    SubEntails (..),
    SubEquiv (..),
    SubExists (..),
    SubForall (..),
    SubImp (..),
    SubOr (..),
    SubReidx (..),
    SubTop (..),
    asmEqualizerIsRegMono,
    asmImFactorEq,
    asmImIncl,
    asmImObj,
    asmPiSubIso,
    asmRegEpiFactor,
    asmRegEpiSurj,
    asmRegMonoPreservedForall,
    asmRegMonoStableReidx,
    satAsmPredIntro,
    satAsmPredSat,
    subAndIntro,
    subAndProj1,
    subAndProj2,
    subBeckChevalleyExists,
    subBeckChevalleyForall,
    subBotElim,
    subExistsAdjLR,
    subExistsAdjRL,
    subExistsViaImEquiv,
    subForallAdjLR,
    subForallAdjRL,
    subFrobenius,
    subImpEval,
    subImpIntro,
    subOrElim,
    subOrInl,
    subOrInr,
    subRefl,
    subReidxAnd,
    subReidxBot,
    subReidxComp,
    subReidxId,
    subReidxImp,
    subReidxMono,
    subReidxOr,
    subReidxTop,
    subTopIntro,
    subTrans,
 )
import Data.Realizability.Topos.Dependent (RTEvalRel, RTExpEq)
import Data.Realizability.Topos.Functor.Dependent (MapRTRel, RTAdjCounitRel, RTAdjUnitRel)
import Data.Realizability.Topos.Geometric.Dependent (
    DirectEpsRel,
    DirectRel,
    GeomTransposeRel,
    RTGeometricMorphism (..),
    RTSing,
    skLoweringDirIso,
    skLoweringGeometricMorphism,
 )
import Data.Realizability.Topos.Limits.Dependent (
    Arg22C (..),
    ConstC (..),
    IdC (..),
    P2,
    RTBangRel,
    RTComp (..),
    RTIso (..),
    RTPair (..),
    RTPairRel,
    RTPred,
    RTTermEq,
    RTUnit (..),
    SatPred (..),
    compRT,
    kiComb,
    mkArg22C,
    mkConstC,
    mkIdC,
    rtMorDom,
    satPredIntro,
 )
import Data.Realizability.Tripos.Dependent (
    PBotPred,
    PEntails (..),
    PExistsGraph (..),
    PExistsPred (..),
    PForallGraph (..),
    PForallPred (..),
    PImpGraph (..),
    PImpPred (..),
    PJoinPred (..),
    PMeetGraph (..),
    PMeetPred (..),
    PReidxGraph (..),
    PReidxPred (..),
    PTopPred (..),
    PTrPred (..),
    realizabilityTripos,
 )
import Data.Realizability.Tripos.Topos.Dependent (
    RTCurryRel (..),
    RTSlice (..),
    RTToTriEq (..),
    RTToTriRel (..),
    TriIso (..),
    TriToRTEq (..),
    TriToRTRel (..),
    realizabilityPowerCarrier,
    rtMorToTriMor,
    rtSetToTriObj,
    rtToTriPreservesComp,
    rtToTriPreservesEq,
    rtToTriPreservesId,
    triMorToRTMor,
    triObjToRTSet,
 )
import Data.Relation.Rewriting.Dependent (Conv)
import Data.Type.Equality.Dependent (Inspect (..), Matchability, sym, trans, (:~:) (Refl))

{- Note [Asm(A) subobject hyperdoctrine and codiscrete tripos]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The category of assemblies @Asm(A)@ is a regular locally cartesian closed
category ("Data.Realizability.Assembly.LCCC.Dependent") whose sub-assembly
doctrine @Sub_(Asm(A))@ ("Data.Realizability.Assembly.RegSub.Dependent") forms
a full first-order Heyting hyperdoctrine:

  1. Over every assembly @(X, eqX, relX)@, @Sub_(Asm(A))(X)@ is a literal
     'HeytingPreorder' ('asmSubHeytingPreorder') from
     "Data.Category.Tripos.Dependent", so every generic intuitionistic theorem
     applies directly to @Sub_(Asm(A))(X)@.
  2. Just as 'AsmLCCC' mirrors 'SliceLCCC' with explicit @(x, eqX, relX)@
     parameters because assembly objects carry function-kinded relations that
     cannot sit in a single existential @obj :: Type@ under strict positivity
     (see Note [Relation to SliceLCCC] in
     "Data.Realizability.Assembly.LCCC.Dependent"), 'AsmRegSubHyperdoctrine'
     and 'AsmRegularLCCC' package the full hyperdoctrine and regular LCCC
     structure over all of @Asm(A)@.
  3. Restricting @Sub_(Asm(A))@ along the codiscrete assembly functor
     @nabla : Set -> Asm(A)@ ('codiscOkAsmSet', 'codiscOkAsmMor') produces a
     literal 'Tripos' instance 'asmCodiscSubTripos' whose entailment, meets,
     implications, reindexing, and quantifiers are 'SubEntails', 'SubAnd',
     'SubImp', 'SubReidx', 'SubExists', and 'SubForall' from
     "Data.Realizability.Assembly.RegSub.Dependent". Because @AsmPred a i@ and
     @TPred (RTPred a) i@ are definitionally equal, 'asmSubTriposEquivPA'
     establishes an exact order isomorphism and full tripos equivalence
     @Sub_(Asm(A)) . nabla ~= P_A@ with 'realizabilityTripos'.
-}

{- Note [Strict isomorphism Set[Sub_(Asm(A)) . nabla] ~= Set[P_A] ~= RT(A)]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Both @asmCodiscSubTripos@ (@Sub_(Asm(A)) . nabla@) and @realizabilityTripos@
(@P_A@) share the same truth-value carrier @Prop = RTPred a@, the same
predicate type @TPred (RTPred a) i = AsmPred a i@, and the same generic
predicate @PTrPred a@. Because 'pEntailsToSubOk' and 'subOkToPEntails' give an
exact order isomorphism on every fiber @(i, okI)@ and preserve meets,
reindexing, and existentials up to bi-entailment, objects @(x, okX, eqX)@ and
morphisms @relF@ of @Set[Sub_(Asm(A)) . nabla]@ and @Set[P_A]@ have identical
carriers and predicates. The functors ('asmSubToPAObj', 'asmSubToPAMor') and
('paToAsmSubObj', 'paToAsmSubMor') are strict inverses on objects and
morphisms, preserve identities, composition, and equality, and compose with
"Data.Realizability.Tripos.Topos.Dependent" (@Set[P_A] ~= RT(A)@) and
'asmSetToRTObj' to unify the full realizability chain:

  @PCA A -> Asm(A) (Regular LCCC, Sub) <-> P_A (Tripos) <-> Set[P_A] ~= RT(A)@.
-}

-- ---------------------------------------------------------------------------
-- 1. Fiber Heyting prealgebra, Asm(A) hyperdoctrine, and regular LCCC
-- ---------------------------------------------------------------------------

-- | Graph relation for binary meets 'SubAnd' in @Sub_(Asm(A))(X)@.
type SubMeetGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    AsmPred a x ->
    Type
data SubMeetGraph a app eqv k s x eqX phi psi mp where
    MkSubMeetGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
        SubMeetGraph a app eqv k s x eqX phi psi (SubAnd a app eqv k s x eqX phi psi)

-- | Graph relation for Heyting implication 'SubImp' in @Sub_(Asm(A))(X)@.
type SubImpGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (x :: Type) ->
    (x -> x -> Type) ->
    AsmPred a x ->
    AsmPred a x ->
    AsmPred a x ->
    Type
data SubImpGraph a app eqv x eqX phi psi h where
    MkSubImpGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
        SubImpGraph a app eqv x eqX phi psi (SubImp a app eqv x eqX phi psi)

-- | Convert 'SubEquiv' to 'PreEquiv' over 'SubEntails'.
subEquivToPreEquiv ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    SubEquiv a app eqv x eqX relX phi psi ->
    PreEquiv (SubEntails a app eqv x eqX relX) phi psi
subEquivToPreEquiv (MkSubEquiv lr rl) = MkPreEquiv lr rl

-- | Convert 'PreEquiv' over 'SubEntails' to 'SubEquiv'.
preEquivToSubEquiv ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x) (psi :: AsmPred a x).
    PreEquiv (SubEntails a app eqv x eqX relX) phi psi ->
    SubEquiv a app eqv x eqX relX phi psi
preEquivToSubEquiv (MkPreEquiv lr rl) = MkSubEquiv lr rl

-- | Construct the exact 'HeytingPreorder' on @Sub_(Asm(A))(X)@ for any assembly @X@.
asmSubHeytingPreorder ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    HeytingPreorder
        (AsmPred a x)
        (AllOk (AsmPred a x))
        (SubEntails a app eqv x eqX relX)
        (SubMeetGraph a app eqv k s x eqX)
        (SubImpGraph a app eqv x eqX)
asmSubHeytingPreorder k s ca setX =
    MkHeytingPreorder
        { hpRefl = \_ -> subRefl k s ca
        , hpTrans = subTrans k s ca
        , hpTop = MkSomeTop MkAllOk (MkIsTop (\_ -> subTopIntro k s ca setX))
        , hpBot = MkSomeBot MkAllOk (MkIsBot (\_ -> subBotElim k s ca))
        , hpMeet = \_ _ ->
            MkSomeMeet
                MkAllOk
                MkSubMeetGraph
                (MkIsMeet (subAndProj1 k s ca setX) (subAndProj2 k s ca setX) (\_ h1 h2 -> subAndIntro k s ca setX h1 h2))
        , hpMeetSpec = \MkSubMeetGraph ->
            MkIsMeet (subAndProj1 k s ca setX) (subAndProj2 k s ca setX) (\_ h1 h2 -> subAndIntro k s ca setX h1 h2)
        , hpJoin = \_ _ ->
            MkSomeJoin
                MkAllOk
                (MkIsJoin (subOrInl k s ca setX) (subOrInr k s ca setX) (\_ h1 h2 -> subOrElim k s ca setX h1 h2))
        , hpImp = \_ _ -> MkSomeImp MkAllOk MkSubImpGraph
        , hpImpSpec = \MkSubImpGraph ->
            MkIsImp
                (\_ h1 h2 -> subTrans k s ca (subAndIntro k s ca setX h1 h2) (subImpEval k s ca setX))
                (\_ _ MkSubMeetGraph h -> subImpIntro k s ca setX h)
        }

-- | Reindexing @f*@ in @Sub_(Asm(A))@ preserves arbitrary Heyting implications ('IsImp').
subReidxPreservesIsImp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> Type)
        (relX :: x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> Type)
        (relY :: y -> a -> Type)
        (grF :: x -> y -> Type)
        (p :: AsmPred a y)
        (q :: AsmPred a y)
        (h :: AsmPred a y).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSetMor a app eqv x eqX relX y eqY relY grF ->
    IsImp (AllOk (AsmPred a y)) (SubEntails a app eqv y eqY relY) (SubMeetGraph a app eqv k s y eqY) p q h ->
    IsImp
        (AllOk (AsmPred a x))
        (SubEntails a app eqv x eqX relX)
        (SubMeetGraph a app eqv k s x eqX)
        (SubReidx a eqv x y eqY grF p)
        (SubReidx a eqv x y eqY grF q)
        (SubReidx a eqv x y eqY grF h)
subReidxPreservesIsImp k s ca morF@(MkAsmSetMor setX setY _ _ _ _ _) (MkIsImp elimH introH) =
    let hToImp = introH MkAllOk MkAllOk MkSubMeetGraph (subImpEval k s ca setY)
        impToH =
            subImpIntro
                k
                s
                ca
                setY
                (elimH MkAllOk (subAndProj1 k s ca setY) (subAndProj2 k s ca setY))
        fHToFImp = subReidxMono k s ca morF impToH
        fImpToFH = subReidxMono k s ca morF hToImp
     in case subReidxImp k s ca morF of
            MkSubEquiv lrImp rlImp ->
                MkIsImp
                    { impElim = \_ zToFH zToFP ->
                        let zToSubImp = subTrans k s ca zToFH (subTrans k s ca fHToFImp lrImp)
                         in subTrans k s ca (subAndIntro k s ca setX zToSubImp zToFP) (subImpEval k s ca setX)
                    , impIntro = \_ _ MkSubMeetGraph mToFQ ->
                        subTrans k s ca (subImpIntro k s ca setX mToFQ) (subTrans k s ca rlImp fImpToFH)
                    }

{- | First-order Heyting hyperdoctrine structure on @Sub_(Asm(A))@ across all
assemblies, packaging the fiber 'HeytingPreorder', reindexing, regular image
existential @Exists_f -| f*@, LCCC universal @f* -| Forall_f@ via @Pi_f@,
Frobenius reciprocity, Beck-Chevalley, and the regular-monomorphism equalizer
sub-doctrine.
See Note [Asm(A) subobject hyperdoctrine and codiscrete tripos].
-}
type AsmRegSubHyperdoctrine ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data AsmRegSubHyperdoctrine a app k s eqv where
    MkAsmRegSubHyperdoctrine ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
        { arshFiber ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
            AsmSet a eqv x eqX relX ->
            HeytingPreorder
                (AsmPred a x)
                (AllOk (AsmPred a x))
                (SubEntails a app eqv x eqX relX)
                (SubMeetGraph a app eqv k s x eqX)
                (SubImpGraph a app eqv x eqX)
        , arshReidxMono ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            SubEntails a app eqv y eqY relY psi1 psi2 ->
            SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2)
        , arshReidxId ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (phi :: AsmPred a x).
            AsmSet a eqv x eqX relX ->
            PreEquiv (SubEntails a app eqv x eqX relX) (SubReidx a eqv x x eqX eqX phi) phi
        , arshReidxComp ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grF :: x -> y -> Type) (grG :: y -> z -> Type) (chi :: AsmPred a z).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            AsmSetMor a app eqv y eqY relY z eqZ relZ grG ->
            PreEquiv (SubEntails a app eqv x eqX relX) (SubReidx a eqv x z eqZ (AsmCompGr x y z grF grG) chi) (SubReidx a eqv x y eqY grF (SubReidx a eqv y z eqZ grG chi))
        , arshReidxTop ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            PreEquiv (SubEntails a app eqv x eqX relX) (SubReidx a eqv x y eqY grF (SubTop a y)) (SubTop a x)
        , arshReidxBot ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (grF :: x -> y -> Type).
            PreEquiv (SubEntails a app eqv x eqX relX) (SubReidx a eqv x y eqY grF (SubBot a y)) (SubBot a x)
        , arshReidxAnd ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            PreEquiv (SubEntails a app eqv x eqX relX) (SubReidx a eqv x y eqY grF (SubAnd a app eqv k s y eqY psi1 psi2)) (SubAnd a app eqv k s x eqX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2))
        , arshReidxOr ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi1 :: AsmPred a y) (psi2 :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            PreEquiv (SubEntails a app eqv x eqX relX) (SubReidx a eqv x y eqY grF (SubOr a app eqv k s y eqY psi1 psi2)) (SubOr a app eqv k s x eqX (SubReidx a eqv x y eqY grF psi1) (SubReidx a eqv x y eqY grF psi2))
        , arshReidxPreservesImp ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (p :: AsmPred a y) (q :: AsmPred a y) (h :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            IsImp (AllOk (AsmPred a y)) (SubEntails a app eqv y eqY relY) (SubMeetGraph a app eqv k s y eqY) p q h ->
            IsImp (AllOk (AsmPred a x)) (SubEntails a app eqv x eqX relX) (SubMeetGraph a app eqv k s x eqX) (SubReidx a eqv x y eqY grF p) (SubReidx a eqv x y eqY grF q) (SubReidx a eqv x y eqY grF h)
        , arshExistsAdjFwd ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            SubEntails a app eqv y eqY relY (SubExists a app eqv k s x eqX relX y grF phi) psi ->
            SubEntails a app eqv x eqX relX phi (SubReidx a eqv x y eqY grF psi)
        , arshExistsAdjBwd ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            SubEntails a app eqv x eqX relX phi (SubReidx a eqv x y eqY grF psi) ->
            SubEntails a app eqv y eqY relY (SubExists a app eqv k s x eqX relX y grF phi) psi
        , arshExistsViaIm ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            PreEquiv (SubEntails a app eqv y eqY relY) (SubExists a app eqv k s x eqX relX y grF phi) (AsmImPred a x (AsmSubReal a app eqv k s x eqX relX phi) y (AsmCompGr x x y eqX grF))
        , arshForallAdjFwd ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            SubEntails a app eqv y eqY relY psi (SubForall a app eqv x eqX relX y grF phi) ->
            SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi) phi
        , arshForallAdjBwd ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            SubEntails a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi) phi ->
            SubEntails a app eqv y eqY relY psi (SubForall a app eqv x eqX relX y grF phi)
        , arshForallViaPi ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            AsmSliceIso
                a
                app
                eqv
                y
                eqY
                relY
                (RTPair y (AsmSecRel x x))
                (AsmPiEq a x relX y eqY x eqX grF)
                (AsmPiReal a app k s x eqX relX y relY x eqX (AsmSubReal a app eqv k s x eqX relX phi) grF eqX)
                (AsmPiProjGr y x x eqY)
                y
                eqY
                (AsmSubReal a app eqv k s y eqY relY (SubForall a app eqv x eqX relX y grF phi))
                eqY
                (PiToForallGr y x eqY)
                (ForallToPiGr a x eqX relX y eqY grF)
        , arshFrobenius ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x) (psi :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            PreEquiv
                (SubEntails a app eqv y eqY relY)
                (SubExists a app eqv k s x eqX relX y grF (SubAnd a app eqv k s x eqX phi (SubReidx a eqv x y eqY grF psi)))
                (SubAnd a app eqv k s y eqY (SubExists a app eqv k s x eqX relX y grF phi) psi)
        , arshBCExists ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX z eqZ relZ grF ->
            AsmSetMor a app eqv y eqY relY z eqZ relZ grG ->
            PreEquiv
                (SubEntails a app eqv y eqY relY)
                (SubExists a app eqv k s (RTPair x y) (AsmPbEq x y eqX eqY) (AsmPbReal a app k s x relX y relY z grF grG) y (AsmPbSndGr x y eqY) (SubReidx a eqv (RTPair x y) x eqX (AsmPbFstGr x y eqX) phi))
                (SubReidx a eqv y z eqZ grG (SubExists a app eqv k s x eqX relX z grF phi))
        , arshBCForall ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (grF :: x -> z -> Type) (grG :: y -> z -> Type) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX z eqZ relZ grF ->
            AsmSetMor a app eqv y eqY relY z eqZ relZ grG ->
            PreEquiv
                (SubEntails a app eqv y eqY relY)
                (SubReidx a eqv y z eqZ grG (SubForall a app eqv x eqX relX z grF phi))
                (SubForall a app eqv (RTPair x y) (AsmPbEq x y eqX eqY) (AsmPbReal a app k s x relX y relY z grF grG) y (AsmPbSndGr x y eqY) (SubReidx a eqv (RTPair x y) x eqX (AsmPbFstGr x y eqX) phi))
        , arshEqRegMono ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (gr1 :: x -> y -> Type) (gr2 :: x -> y -> Type).
            IsRegMonoPred a app eqv x eqX relX (AsmEqualizerPred a eqv k x y eqY gr1 gr2)
        , arshRegMonoReidx ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (psi :: AsmPred a y).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            IsRegMonoPred a app eqv y eqY relY psi ->
            IsRegMonoPred a app eqv x eqX relX (SubReidx a eqv x y eqY grF psi)
        , arshRegMonoForall ::
            forall (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grF :: x -> y -> Type) (phi :: AsmPred a x).
            AsmSetMor a app eqv x eqX relX y eqY relY grF ->
            IsRegMonoPred a app eqv x eqX relX phi ->
            IsRegMonoPred a app eqv y eqY relY (SubForall a app eqv x eqX relX y grF phi)
        } ->
        AsmRegSubHyperdoctrine a app k s eqv

-- | Construct the first-order subobject hyperdoctrine of @Asm(A)@ for any total combinatory algebra.
asmRegSubHyperdoctrine ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmRegSubHyperdoctrine a app k s eqv
asmRegSubHyperdoctrine k s ca =
    MkAsmRegSubHyperdoctrine
        { arshFiber = asmSubHeytingPreorder k s ca
        , arshReidxMono = subReidxMono k s ca
        , arshReidxId = \setX -> subEquivToPreEquiv (subReidxId k s ca setX)
        , arshReidxComp = \morF morG -> subEquivToPreEquiv (subReidxComp k s ca morF morG)
        , arshReidxTop = \morF -> subEquivToPreEquiv (subReidxTop k s ca morF)
        , arshReidxBot = subEquivToPreEquiv (subReidxBot k s ca)
        , arshReidxAnd = \morF -> subEquivToPreEquiv (subReidxAnd k s ca morF)
        , arshReidxOr = \morF -> subEquivToPreEquiv (subReidxOr k s ca morF)
        , arshReidxPreservesImp = subReidxPreservesIsImp k s ca
        , arshExistsAdjFwd = subExistsAdjLR k s ca
        , arshExistsAdjBwd = subExistsAdjRL k s ca
        , arshExistsViaIm = \morF -> subEquivToPreEquiv (subExistsViaImEquiv k s ca morF)
        , arshForallAdjFwd = subForallAdjRL k s ca
        , arshForallAdjBwd = subForallAdjLR k s ca
        , arshForallViaPi = asmPiSubIso k s ca
        , arshFrobenius = \morF -> subEquivToPreEquiv (subFrobenius k s ca morF)
        , arshBCExists = \morF morG -> subEquivToPreEquiv (subBeckChevalleyExists k s ca morF morG)
        , arshBCForall = \morF morG -> subEquivToPreEquiv (subBeckChevalleyForall k s ca morF morG)
        , arshEqRegMono = asmEqualizerIsRegMono k s ca
        , arshRegMonoReidx = asmRegMonoStableReidx k s ca
        , arshRegMonoForall = asmRegMonoPreservedForall k s ca
        }

{- | Unified regular locally cartesian closed category package for @Asm(A)@:
bundles 'AsmLCCC', regular image factorization, and the subobject hyperdoctrine
'AsmRegSubHyperdoctrine'.
-}
type AsmRegularLCCC ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data AsmRegularLCCC a app k s eqv where
    MkAsmRegularLCCC ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
        -- | Locally cartesian closed structure on @Asm(A)@.
        AsmLCCC a app k s eqv ->
        -- | First-order subobject Heyting hyperdoctrine @Sub_(Asm(A))@.
        AsmRegSubHyperdoctrine a app k s eqv ->
        -- | Regular image assembly @Im(h)@.
        ( forall (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
          AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
          AsmSet a eqv y eqY (AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH))
        ) ->
        -- | Monic inclusion @Im(h) >-> Y@.
        ( forall (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
          AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
          AsmSetMor a app eqv y eqY (AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH)) y eqY relY eqY
        ) ->
        -- | Regular epimorphism @Z ->> Im(h)@.
        ( forall (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
          AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
          AsmSetMor a app eqv z eqZ relZ y eqY (AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH)) grH
        ) ->
        -- | Factorization law @regEpi ; imIncl = h@.
        ( forall (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
          AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
          AsmSetMorEq a z relZ y eqY (AsmCompGr z y y grH eqY) grH
        ) ->
        -- | Effective surjectivity of the regular-epimorphic factor.
        ( forall (z :: Type) (eqZ :: z -> z -> Type) (relZ :: z -> a -> Type) (y :: Type) (eqY :: y -> y -> Type) (relY :: y -> a -> Type) (grH :: z -> y -> Type).
          AsmSetMor a app eqv z eqZ relZ y eqY relY grH ->
          forall {vy :: y}.
          foreach (r :: a) ->
          AsmSubReal a app eqv k s y eqY relY (AsmImPred a z relZ y grH) vy r ->
          AsmRegEpiWitness a z relZ y grH vy (P2 app k s r)
        ) ->
        AsmRegularLCCC a app k s eqv

-- | Extract the 'AsmLCCC' witness from 'AsmRegularLCCC'.
arlLCCC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    AsmRegularLCCC a app k s eqv ->
    AsmLCCC a app k s eqv
arlLCCC (MkAsmRegularLCCC lccc _ _ _ _ _ _) = lccc

-- | Extract the 'AsmRegSubHyperdoctrine' witness from 'AsmRegularLCCC'.
arlSubDoctrine ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
    AsmRegularLCCC a app k s eqv ->
    AsmRegSubHyperdoctrine a app k s eqv
arlSubDoctrine (MkAsmRegularLCCC _ subD _ _ _ _ _) = subD

-- | Every total combinatory algebra @A@ gives a regular LCCC @Asm(A)@ with its subobject hyperdoctrine.
asmRegularLCCC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmRegularLCCC a app k s eqv
asmRegularLCCC k s ca =
    MkAsmRegularLCCC
        (asmIsLCCC k s ca)
        (asmRegSubHyperdoctrine k s ca)
        (asmImObj k s ca)
        (asmImIncl k s ca)
        (asmRegEpiFactor k s ca)
        asmImFactorEq
        (asmRegEpiSurj k s ca)

-- ---------------------------------------------------------------------------
-- 2. Domain-witnessed codiscrete assemblies and exact Tripos Sub_(Asm(A)) . nabla
-- ---------------------------------------------------------------------------

-- | Domain-witnessed codiscrete realizability relation: every @r :: a@ realizes every @v :: i@ with @okI v@.
type CodiscOkReal :: forall (a :: Type) (i :: Type) -> (i -> Type) -> i -> a -> Type
data CodiscOkReal a i okI v r where
    MkCodiscOkReal ::
        forall {a :: Type} {i :: Type} {okI :: i -> Type} {v :: i} {r :: a}.
        okI v ->
        CodiscOkReal a i okI v r

-- | Domain-witnessed codiscrete assembly @nabla(i, okI)@ in @Asm(A)@.
codiscOkAsmSet ::
    forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type).
    AsmSet a eqv i (:~:) (CodiscOkReal a i okI)
codiscOkAsmSet =
    MkAsmSet
        { asmSetRefl = Refl
        , asmSetSym = sym
        , asmSetTrans = trans
        , asmSetSat = \_ _ _ (MkCodiscOkReal oi) -> MkCodiscOkReal oi
        , asmSetResp = \_ Refl (MkCodiscOkReal oi) -> MkCodiscOkReal oi
        }

-- | Lift any 'SetFun' morphism @f : (i, okI) -> (j, okJ)@ into @Asm(A)@ as @nabla(f)@.
codiscOkAsmMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SetFun i j okI okJ f ->
    AsmSetMor a app eqv i (:~:) (CodiscOkReal a i okI) j (:~:) (CodiscOkReal a j okJ) f
codiscOkAsmMor k s ca sf = case mkIdC k s ca of
    MkIdC ic _ ->
        MkAsmSetMor
            codiscOkAsmSet
            codiscOkAsmSet
            (\_ (MkCodiscOkReal oi) -> case sfTotal sf oi of MkSomeRelOut _ fxy -> MkSomeAsmVal fxy)
            (\_ _ (MkCodiscOkReal oi) _ Refl f1 f2 -> sfFun sf oi f1 f2)
            (\_ _ Refl Refl fxy -> fxy)
            ic
            (\_ (MkCodiscOkReal oi) fxy -> MkCodiscOkReal (sfCodOk sf oi fxy))

-- | Entailment in the codiscrete sub-assembly tripos @Sub_(Asm(A))(nabla(i, okI))@.
type SubOkEnt ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    Type
data SubOkEnt a app eqv i okI phi psi where
    MkSubOkEnt ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
        {unSubOkEnt :: SubEntails a app eqv i (:~:) (CodiscOkReal a i okI) phi psi} ->
        SubOkEnt a app eqv i okI phi psi

-- | Meet graph relation for @Sub_(Asm(A))(nabla(i, okI))@.
type SubOkMeetGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (i :: Type) ->
    (i -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    TPred (RTPred a) i ->
    Type
data SubOkMeetGraph a app eqv k s i okI phi psi mp where
    MkSubOkMeetGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
        SubOkMeetGraph a app eqv k s i okI phi psi (SubAnd a app eqv k s i (:~:) phi psi)

-- | Implication graph relation for @Sub_(Asm(A))(nabla(i, okI))@.
type SubOkImpGraph ::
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
data SubOkImpGraph a app eqv i okI phi psi h where
    MkSubOkImpGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
        SubOkImpGraph a app eqv i okI phi psi (SubImp a app eqv i (:~:) phi psi)

-- | Reindexing graph relation for @Sub_(Asm(A))(nabla(i, okI))@.
type SubOkReidxGraph ::
    forall (a :: Type) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (RTPred a) j ->
    TPred (RTPred a) i ->
    Type
data SubOkReidxGraph a eqv i j okI okJ f phi psi where
    MkSubOkReidxGraph ::
        forall (a :: Type) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) j).
        SubOkReidxGraph a eqv i j okI okJ f phi (SubReidx a eqv i j (:~:) f phi)

-- | Existential quantifier graph relation for @Sub_(Asm(A))(nabla(i, okI))@.
type SubOkExistsGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) j ->
    Type
data SubOkExistsGraph a app eqv k s i j okI okJ f phi psi where
    MkSubOkExistsGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (k :: a) (s :: a) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
        SubOkExistsGraph a app eqv k s i j okI okJ f phi (SubExists a app eqv k s i (:~:) (CodiscOkReal a i okI) j f phi)

-- | Universal quantifier graph relation for @Sub_(Asm(A))(nabla(i, okI))@.
type SubOkForallGraph ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    forall (i :: Type) (j :: Type) ->
    (i -> Type) ->
    (j -> Type) ->
    (i -> j -> Type) ->
    TPred (RTPred a) i ->
    TPred (RTPred a) j ->
    Type
data SubOkForallGraph a app eqv i j okI okJ f phi psi where
    MkSubOkForallGraph ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
        SubOkForallGraph a app eqv i j okI okJ f phi (SubForall a app eqv i (:~:) (CodiscOkReal a i okI) j f phi)

-- | Fiber Heyting prealgebra on @Sub_(Asm(A))(nabla(i, okI))@.
asmCodiscSubHeytingPreorder ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    HeytingPreorder
        (TPred (RTPred a) i)
        (AllOk (TPred (RTPred a) i))
        (SubOkEnt a app eqv i okI)
        (SubOkMeetGraph a app eqv k s i okI)
        (SubOkImpGraph a app eqv i okI)
asmCodiscSubHeytingPreorder k s ca =
    let setI = codiscOkAsmSet @a @eqv @i @okI
     in MkHeytingPreorder
            { hpRefl = \_ -> MkSubOkEnt (subRefl k s ca)
            , hpTrans = \(MkSubOkEnt h1) (MkSubOkEnt h2) -> MkSubOkEnt (subTrans k s ca h1 h2)
            , hpTop = MkSomeTop MkAllOk (MkIsTop (\_ -> MkSubOkEnt (subTopIntro k s ca setI)))
            , hpBot = MkSomeBot MkAllOk (MkIsBot (\_ -> MkSubOkEnt (subBotElim k s ca)))
            , hpMeet = \_ _ ->
                MkSomeMeet
                    MkAllOk
                    MkSubOkMeetGraph
                    ( MkIsMeet
                        (MkSubOkEnt (subAndProj1 k s ca setI))
                        (MkSubOkEnt (subAndProj2 k s ca setI))
                        (\_ (MkSubOkEnt h1) (MkSubOkEnt h2) -> MkSubOkEnt (subAndIntro k s ca setI h1 h2))
                    )
            , hpMeetSpec = \MkSubOkMeetGraph ->
                MkIsMeet
                    (MkSubOkEnt (subAndProj1 k s ca setI))
                    (MkSubOkEnt (subAndProj2 k s ca setI))
                    (\_ (MkSubOkEnt h1) (MkSubOkEnt h2) -> MkSubOkEnt (subAndIntro k s ca setI h1 h2))
            , hpJoin = \_ _ ->
                MkSomeJoin
                    MkAllOk
                    ( MkIsJoin
                        (MkSubOkEnt (subOrInl k s ca setI))
                        (MkSubOkEnt (subOrInr k s ca setI))
                        (\_ (MkSubOkEnt h1) (MkSubOkEnt h2) -> MkSubOkEnt (subOrElim k s ca setI h1 h2))
                    )
            , hpImp = \_ _ -> MkSomeImp MkAllOk MkSubOkImpGraph
            , hpImpSpec = \MkSubOkImpGraph ->
                MkIsImp
                    (\_ (MkSubOkEnt h1) (MkSubOkEnt h2) -> MkSubOkEnt (subTrans k s ca (subAndIntro k s ca setI h1 h2) (subImpEval k s ca setI)))
                    (\_ _ MkSubOkMeetGraph (MkSubOkEnt h) -> MkSubOkEnt (subImpIntro k s ca setI h))
            }

-- | Identity reindexing law for @Sub_(Asm(A))(nabla(i, okI))@ along 'IdRel'.
asmCodiscReidxId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubReidx a eqv i i (:~:) (IdRel i) phi) phi
asmCodiscReidxId k s ca = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er (MkSubReidx MkIdRel sp)) -> case apply2 ca c rx rp of
                        Reveal cr Refl -> satAsmPredSat ca cr r0 (caTrans ca (lC rx rp) er) sp
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ sp -> case apply2 ca c rx rp of
                        Reveal cr Refl -> satAsmPredIntro ca codiscOkAsmSet cr (MkSubReidx MkIdRel (satAsmPredSat ca cr rp (lC rx rp) sp))
                    )
                )
            )

-- | Composition reindexing law for @Sub_(Asm(A))(nabla(-))@ along 'TriCompRel'.
asmCodiscReidxComp ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (l :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (g :: j -> l -> Type) (phi :: TPred (RTPred a) l).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv
        (SubOkEnt a app eqv i okI)
        (SubReidx a eqv i l (:~:) (TriCompRel i j l g f) phi)
        (SubReidx a eqv i j (:~:) f (SubReidx a eqv j l (:~:) g phi))
asmCodiscReidxComp k s ca = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er (MkSubReidx (MkTriCompRel fxy gyz) sp)) -> case apply2 ca c rx rp of
                        Reveal _ Refl ->
                            MkSatAsmPred Refl r0 (caTrans ca (lC rx rp) er) (MkSubReidx fxy (MkSatAsmPred Refl r0 (caRefl ca r0) (MkSubReidx gyz sp)))
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl _ er (MkSubReidx fxy (MkSatAsmPred Refl r1 er1 (MkSubReidx gyz sp)))) -> case apply2 ca c rx rp of
                        Reveal _ Refl ->
                            MkSatAsmPred Refl r1 (caTrans ca (lC rx rp) (caTrans ca er er1)) (MkSubReidx (MkTriCompRel fxy gyz) sp)
                    )
                )
            )

-- | Existential Beck-Chevalley in @Sub_(Asm(A)) . nabla@ along any 'SetPullback'.
asmCodiscBCExists ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (y :: Type) (z :: Type) (p :: Type) (okX :: x -> Type) (okY :: y -> Type) (okZ :: z -> Type) (okP :: p -> Type) (f :: x -> z -> Type) (g :: y -> z -> Type) (p1 :: p -> x -> Type) (p2 :: p -> y -> Type) (phi :: TPred (RTPred a) x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SetPullback x y z p okX okY okZ okP f g p1 p2 ->
    PreEquiv
        (SubOkEnt a app eqv y okY)
        (SubExists a app eqv k s p (:~:) (CodiscOkReal a p okP) y p2 (SubReidx a eqv p x (:~:) p1 phi))
        (SubReidx a eqv y z (:~:) g (SubExists a app eqv k s x (:~:) (CodiscOkReal a x okX) z f phi))
asmCodiscBCExists k s ca pb = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \ry rp (MkCodiscOkReal oy) (MkSatAsmPred Refl r0 er (MkSubExists p2xv (MkCodiscOkReal op) (MkSatAsmPred Refl r2 e2 (MkSubReidx p1xu spPhi)))) ->
                        let ox = sfCodOk (spP1 pb) op p1xu
                         in case (sfTotal (spF pb) ox, sfTotal (spG pb) oy) of
                                (MkSomeRelOut _ fuw, MkSomeRelOut _ gvw) ->
                                    case spComm pb op p1xu p2xv fuw gvw of
                                        Refl -> case kiComb k s ca of
                                            Reveal ki Refl -> case caApply ca r0 ki of
                                                Reveal p2r0 Refl -> case apply2 ca c ry rp of
                                                    Reveal _ Refl ->
                                                        MkSatAsmPred
                                                            Refl
                                                            r0
                                                            (caTrans ca (lC ry rp) er)
                                                            (MkSubReidx gvw (MkSatAsmPred Refl r0 (caRefl ca r0) (MkSubExists fuw (MkCodiscOkReal ox) (satAsmPredSat ca p2r0 r2 e2 spPhi))))
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \ry rp (MkCodiscOkReal oy) (MkSatAsmPred Refl _ er (MkSubReidx gvw (MkSatAsmPred Refl r1 e1 (MkSubExists fuw (MkCodiscOkReal ox) spPhi)))) ->
                        case spFill pb ox oy fuw gvw of
                            MkSomePbWitness op p1xu p2xv -> case kiComb k s ca of
                                Reveal ki Refl -> case caApply ca r1 ki of
                                    Reveal p2r1 Refl -> case apply2 ca c ry rp of
                                        Reveal _ Refl ->
                                            MkSatAsmPred
                                                Refl
                                                r1
                                                (caTrans ca (lC ry rp) (caTrans ca er e1))
                                                (MkSubExists p2xv (MkCodiscOkReal op) (MkSatAsmPred Refl p2r1 (caRefl ca p2r1) (MkSubReidx p1xu spPhi)))
                    )
                )
            )

-- | Universal Beck-Chevalley in @Sub_(Asm(A)) . nabla@ along any 'SetPullback'.
asmCodiscBCForall ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (y :: Type) (z :: Type) (p :: Type) (okX :: x -> Type) (okY :: y -> Type) (okZ :: z -> Type) (okP :: p -> Type) (f :: x -> z -> Type) (g :: y -> z -> Type) (p1 :: p -> x -> Type) (p2 :: p -> y -> Type) (phi :: TPred (RTPred a) x).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SetPullback x y z p okX okY okZ okP f g p1 p2 ->
    PreEquiv
        (SubOkEnt a app eqv y okY)
        (SubReidx a eqv y z (:~:) g (SubForall a app eqv x (:~:) (CodiscOkReal a x okX) z f phi))
        (SubForall a app eqv p (:~:) (CodiscOkReal a p okP) y p2 (SubReidx a eqv p x (:~:) p1 phi))
asmCodiscBCForall k s ca pb = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \ry rp _ (MkSatAsmPred Refl _ er (MkSubReidx gvw (MkSatAsmPred Refl r1 e1 (MkSubForall hAll)))) ->
                        case apply2 ca c ry rp of
                            Reveal _ Refl ->
                                MkSatAsmPred
                                    Refl
                                    r1
                                    (caTrans ca (lC ry rp) (caTrans ca er e1))
                                    ( MkSubForall
                                        ( \rP (MkCodiscOkReal op) p2xv ->
                                            case sfTotal (spP1 pb) op of
                                                MkSomeRelOut ox p1xu -> case sfTotal (spF pb) ox of
                                                    MkSomeRelOut _ fuw -> case spComm pb op p1xu p2xv fuw gvw of
                                                        Refl -> case caApply ca r1 rP of
                                                            Reveal r1p Refl ->
                                                                MkSatAsmPred Refl r1p (caRefl ca r1p) (MkSubReidx p1xu (hAll rP (MkCodiscOkReal ox) fuw))
                                        )
                                    )
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \ry rp (MkCodiscOkReal oy) (MkSatAsmPred Refl r0 er (MkSubForall hAll)) ->
                        case sfTotal (spG pb) oy of
                            MkSomeRelOut _ gvw -> case apply2 ca c ry rp of
                                Reveal _ Refl ->
                                    MkSatAsmPred
                                        Refl
                                        r0
                                        (caTrans ca (lC ry rp) er)
                                        ( MkSubReidx
                                            gvw
                                            ( MkSatAsmPred
                                                Refl
                                                r0
                                                (caRefl ca r0)
                                                ( MkSubForall
                                                    ( \rA (MkCodiscOkReal ox) fuw ->
                                                        case spFill pb ox oy fuw gvw of
                                                            MkSomePbWitness op p1xu p2xv -> case hAll rA (MkCodiscOkReal op) p2xv of
                                                                MkSatAsmPred Refl r2 e2 (MkSubReidx p1xu' spPhi) -> case sfFun (spP1 pb) op p1xu' p1xu of
                                                                    Refl -> case caApply ca r0 rA of
                                                                        Reveal r0a Refl -> satAsmPredSat ca r0a r2 e2 spPhi
                                                    )
                                                )
                                            )
                                        )
                    )
                )
            )

-- | Generic predicate law in @Sub_(Asm(A)) . nabla@: @chi_phi*(tr) <=> phi@.
asmCodiscGeneric ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubReidx a eqv i (RTPred a) (:~:) (ChiRel (RTPred a) i phi) (PTrPred a)) phi
asmCodiscGeneric k s ca = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl _ er (MkSubReidx MkChiRel (MkSatAsmPred Refl r1 e1 (MkPTrPred pr1)))) ->
                        case apply2 ca c rx rp of
                            Reveal _ Refl -> MkSatAsmPred Refl r1 (caTrans ca (lC rx rp) (caTrans ca er e1)) pr1
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er pr0) ->
                        case apply2 ca c rx rp of
                            Reveal _ Refl ->
                                MkSatAsmPred
                                    Refl
                                    r0
                                    (caTrans ca (lC rx rp) er)
                                    (MkSubReidx MkChiRel (MkSatAsmPred Refl r0 (caRefl ca r0) (MkPTrPred pr0)))
                    )
                )
            )

{- | The codiscrete sub-assembly tripos @Sub_(Asm(A)) . nabla@ as a literal
'Tripos' instance from "Data.Category.Tripos.Dependent", built directly from
'SubEntails', 'SubAnd', 'SubOr', 'SubImp', 'SubReidx', 'SubExists', and
'SubForall'.
See Note [Asm(A) subobject hyperdoctrine and codiscrete tripos].
-}
asmCodiscSubTripos ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    Tripos
        (RTPred a)
        (SubOkEnt a app eqv)
        (SubOkMeetGraph a app eqv k s)
        (SubOkImpGraph a app eqv)
        (SubOkReidxGraph a eqv)
        (SubOkExistsGraph a app eqv k s)
        (SubOkForallGraph a app eqv)
        (PTrPred a)
asmCodiscSubTripos k s ca =
    MkTripos
        { trFiber = asmCodiscSubHeytingPreorder k s ca
        , trReidxTot = \_ -> MkSomeTriposPred MkSubOkReidxGraph
        , trReidxMono = \sf MkSubOkReidxGraph MkSubOkReidxGraph (MkSubOkEnt h) ->
            MkSubOkEnt (subReidxMono k s ca (codiscOkAsmMor k s ca sf) h)
        , trReidxId = \MkSubOkReidxGraph -> asmCodiscReidxId k s ca
        , trReidxComp = \_ _ MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph -> asmCodiscReidxComp k s ca
        , trReidxPreservesImp = \sf (MkIsImp eH iH) MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph ->
            let isSubImp =
                    MkIsImp
                        (\oZ h1 h2 -> unSubOkEnt (eH oZ (MkSubOkEnt h1) (MkSubOkEnt h2)))
                        (\oZ oM MkSubMeetGraph h -> unSubOkEnt (iH oZ oM MkSubOkMeetGraph (MkSubOkEnt h)))
             in case subReidxPreservesIsImp k s ca (codiscOkAsmMor k s ca sf) isSubImp of
                    MkIsImp eFH iFH ->
                        MkIsImp
                            (\oZ (MkSubOkEnt h1) (MkSubOkEnt h2) -> MkSubOkEnt (eFH oZ h1 h2))
                            (\oZ oM MkSubOkMeetGraph (MkSubOkEnt h) -> MkSubOkEnt (iFH oZ oM MkSubMeetGraph h))
        , trExistsTot = \_ -> MkSomeTriposPred MkSubOkExistsGraph
        , trExistsAdjFwd = \sf MkSubOkExistsGraph MkSubOkReidxGraph (MkSubOkEnt h) ->
            MkSubOkEnt (subExistsAdjLR k s ca (codiscOkAsmMor k s ca sf) h)
        , trExistsAdjBwd = \sf MkSubOkExistsGraph MkSubOkReidxGraph (MkSubOkEnt h) ->
            MkSubOkEnt (subExistsAdjRL k s ca (codiscOkAsmMor k s ca sf) h)
        , trForallTot = \_ -> MkSomeTriposPred MkSubOkForallGraph
        , trForallAdjFwd = \sf MkSubOkForallGraph MkSubOkReidxGraph (MkSubOkEnt h) ->
            MkSubOkEnt (subForallAdjRL k s ca (codiscOkAsmMor k s ca sf) h)
        , trForallAdjBwd = \sf MkSubOkForallGraph MkSubOkReidxGraph (MkSubOkEnt h) ->
            MkSubOkEnt (subForallAdjLR k s ca (codiscOkAsmMor k s ca sf) h)
        , trBCExists = \pb MkSubOkReidxGraph MkSubOkExistsGraph MkSubOkExistsGraph MkSubOkReidxGraph ->
            asmCodiscBCExists k s ca pb
        , trBCForall = \pb MkSubOkReidxGraph MkSubOkForallGraph MkSubOkForallGraph MkSubOkReidxGraph ->
            asmCodiscBCForall k s ca pb
        , trGeneric = \MkSubOkReidxGraph -> asmCodiscGeneric k s ca
        }

-- ---------------------------------------------------------------------------
-- 3. Exact Tripos equivalence Sub_(Asm(A)) . nabla ~= P_A
-- ---------------------------------------------------------------------------

-- | Forward order isomorphism @P_A(i, okI) -> Sub_(Asm(A))(nabla(i, okI))@.
pEntailsToSubOk ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PEntails a app eqv i okI phi psi ->
    SubOkEnt a app eqv i okI phi psi
pEntailsToSubOk k _ ca (MkPEntails e hE) = case mkConstC k ca e of
    MkConstC c lC ->
        MkSubOkEnt
            ( MkSubEntails
                c
                ( \rx rp (MkCodiscOkReal oi) (MkSatAsmPred Refl r0 er pv) -> case apply2 ca c rx rp of
                    Reveal _ Refl -> case hE oi rp (MkSatPred r0 er pv) of
                        MkSatPred r1 e1 pv1 ->
                            MkSatAsmPred Refl r1 (caTrans ca (caAppL ca rp (lC rx)) e1) pv1
                )
            )

-- | Backward order isomorphism @Sub_(Asm(A))(nabla(i, okI)) -> P_A(i, okI)@.
subOkToPEntails ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SubOkEnt a app eqv i okI phi psi ->
    PEntails a app eqv i okI phi psi
subOkToPEntails k _ ca (MkSubOkEnt (MkSubEntails e hE)) = case caApply ca e k of
    Reveal ek Refl ->
        MkPEntails
            ek
            ( \oi rp (MkSatPred r0 er pv) -> case hE k rp (MkCodiscOkReal oi) (MkSatAsmPred Refl r0 er pv) of
                MkSatAsmPred Refl r1 e1 pv1 -> MkSatPred r1 e1 pv1
            )

-- | Convert 'PAEntails' from "Data.Realizability.Assembly.RegSub.Dependent" into 'PEntails' at @AllOk@.
paEntailsToPEntails ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
    PAEntails a app eqv i phi psi ->
    PEntails a app eqv i (AllOk i) phi psi
paEntailsToPEntails (MkPAEntails e hE) = MkPEntails e (\MkAllOk -> hE)

-- | Convert 'PEntails' at @AllOk@ into 'PAEntails' from "Data.Realizability.Assembly.RegSub.Dependent".
pEntailsToPAEntails ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
    PEntails a app eqv i (AllOk i) phi psi ->
    PAEntails a app eqv i phi psi
pEntailsToPAEntails (MkPEntails e hE) = MkPAEntails e (hE MkAllOk)

-- | Convert @SubEntails@ over 'CodiscReal' into 'SubOkEnt' at @AllOk@.
codiscSubToSubOk ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
    SubEntails a app eqv i (:~:) (CodiscReal a i) phi psi ->
    SubOkEnt a app eqv i (AllOk i) phi psi
codiscSubToSubOk (MkSubEntails e hE) =
    MkSubOkEnt (MkSubEntails e (\rx rp (MkCodiscOkReal MkAllOk) -> hE rx rp MkCodiscReal))

-- | Convert 'SubOkEnt' at @AllOk@ into @SubEntails@ over 'CodiscReal'.
subOkToCodiscSub ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (phi :: AsmPred a i) (psi :: AsmPred a i).
    SubOkEnt a app eqv i (AllOk i) phi psi ->
    SubEntails a app eqv i (:~:) (CodiscReal a i) phi psi
subOkToCodiscSub (MkSubOkEnt (MkSubEntails e hE)) =
    MkSubEntails e (\rx rp MkCodiscReal -> hE rx rp (MkCodiscOkReal MkAllOk))

-- | Equivalence of top predicates: @SubTop <=> PTopPred@.
asmSubTopEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubTop a i) (PTopPred a i)
asmSubTopEquivPA k s ca = case mkIdC k s ca of
    MkIdC ic _ ->
        MkPreEquiv
            (pEntailsToSubOk k s ca (MkPEntails ic (\_ r _ -> case caApply ca ic r of Reveal ir Refl -> satPredIntro ca ir MkPTopPred)))
            (MkSubOkEnt (subTopIntro k s ca codiscOkAsmSet))

-- | Equivalence of bottom predicates: @SubBot <=> PBotPred@.
asmSubBotEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubBot a i) (PBotPred a i)
asmSubBotEquivPA k s ca =
    MkPreEquiv
        (MkSubOkEnt (subBotElim k s ca))
        (pEntailsToSubOk k s ca (MkPEntails k (\_ _ (MkSatPred _ _ bot) -> case bot of {})))

-- | Equivalence of binary meets: @SubAnd <=> PMeetPred@.
asmSubMeetEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubAnd a app eqv k s i (:~:) phi psi) (PMeetPred a @m app k s eqv i phi psi)
asmSubMeetEquivPA k s ca =
    let hpSub = asmCodiscSubHeytingPreorder @a @app @eqv @i @okI k s ca
        hpPA = trFiber (realizabilityTripos k s ca) @i @okI
        gSub :: SubOkMeetGraph a app eqv k s i okI phi psi (SubAnd a app eqv k s i (:~:) phi psi)
        gSub = MkSubOkMeetGraph
        gPA :: PMeetGraph a app k s eqv i okI phi psi (PMeetPred a @m app k s eqv i phi psi)
        gPA = MkPMeetGraph
     in case (hpMeetSpec hpSub gSub, hpMeetSpec hpPA gPA) of
            (MkIsMeet sL sR sU, MkIsMeet pL pR pU) ->
                MkPreEquiv
                    (pEntailsToSubOk k s ca (pU MkAllOk (subOkToPEntails k s ca sL) (subOkToPEntails k s ca sR)))
                    (sU MkAllOk (pEntailsToSubOk k s ca pL) (pEntailsToSubOk k s ca pR))

-- | Equivalence of binary joins: @SubOr <=> PJoinPred@.
asmSubJoinEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubOr a app eqv k s i (:~:) phi psi) (PJoinPred a @m app k s eqv i phi psi)
asmSubJoinEquivPA k s ca = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er orW) -> case apply2 ca c rx rp of
                        Reveal _ Refl ->
                            let eCr0 = caTrans ca (lC rx rp) er
                             in case orW of
                                    MkSubOrL eTag (MkSatAsmPred Refl r1 e1 pv) ->
                                        MkSatAsmPred Refl r0 eCr0 (MkPJoinL eTag (MkSatPred r1 e1 pv))
                                    MkSubOrR eTag (MkSatAsmPred Refl r1 e1 pv) ->
                                        MkSatAsmPred Refl r0 eCr0 (MkPJoinR eTag (MkSatPred r1 e1 pv))
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er jnW) -> case apply2 ca c rx rp of
                        Reveal _ Refl ->
                            let eCr0 = caTrans ca (lC rx rp) er
                             in case jnW of
                                    MkPJoinL eTag (MkSatPred r1 e1 pv) ->
                                        MkSatAsmPred Refl r0 eCr0 (MkSubOrL eTag (MkSatAsmPred Refl r1 e1 pv))
                                    MkPJoinR eTag (MkSatPred r1 e1 pv) ->
                                        MkSatAsmPred Refl r0 eCr0 (MkSubOrR eTag (MkSatAsmPred Refl r1 e1 pv))
                    )
                )
            )

-- | Equivalence of Heyting implications: @SubImp <=> PImpPred@.
asmSubImpEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubImp a app eqv i (:~:) phi psi) (PImpPred a @m app eqv i phi psi)
asmSubImpEquivPA k s ca =
    let hpSub = asmCodiscSubHeytingPreorder @a @app @eqv @i @okI k s ca
        hpPA = trFiber (realizabilityTripos k s ca) @i @okI
        gImpSub :: SubOkImpGraph a app eqv i okI phi psi (SubImp a app eqv i (:~:) phi psi)
        gImpSub = MkSubOkImpGraph
        gImpPA :: PImpGraph a app eqv i okI phi psi (PImpPred a @m app eqv i phi psi)
        gImpPA = MkPImpGraph
        gMeetSub :: SubOkMeetGraph a app eqv k s i okI (PImpPred a @m app eqv i phi psi) phi (SubAnd a app eqv k s i (:~:) (PImpPred a @m app eqv i phi psi) phi)
        gMeetSub = MkSubOkMeetGraph
        gMeetPA :: PMeetGraph a app k s eqv i okI (SubImp a app eqv i (:~:) phi psi) phi (PMeetPred a @m app k s eqv i (SubImp a app eqv i (:~:) phi psi) phi)
        gMeetPA = MkPMeetGraph
     in case (hpImpSpec hpSub gImpSub, hpImpSpec hpPA gImpPA) of
            (MkIsImp sElim sIntro, MkIsImp pElim pIntro) ->
                let sMeet = hpMeetSpec hpSub gMeetSub
                    pMeet = hpMeetSpec hpPA gMeetPA
                    fwd =
                        pEntailsToSubOk
                            k
                            s
                            ca
                            ( pIntro
                                MkAllOk
                                MkAllOk
                                gMeetPA
                                (subOkToPEntails k s ca (sElim MkAllOk (pEntailsToSubOk k s ca (meetProjL pMeet)) (pEntailsToSubOk k s ca (meetProjR pMeet))))
                            )
                    bwd =
                        sIntro
                            MkAllOk
                            MkAllOk
                            gMeetSub
                            (pEntailsToSubOk k s ca (pElim MkAllOk (subOkToPEntails k s ca (meetProjL sMeet)) (subOkToPEntails k s ca (meetProjR sMeet))))
                 in MkPreEquiv fwd bwd

-- | Equivalence of reindexing: @SubReidx <=> PReidxPred@.
asmSubReidxEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (psi :: TPred (RTPred a) j).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv (SubOkEnt a app eqv i okI) (SubReidx a eqv i j (:~:) f psi) (PReidxPred a eqv i j f psi)
asmSubReidxEquivPA k s ca = case mkArg22C k s ca of
    MkArg22C c lC ->
        MkPreEquiv
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er (MkSubReidx fxy (MkSatAsmPred Refl r1 e1 pv))) ->
                        case apply2 ca c rx rp of
                            Reveal _ Refl -> MkSatAsmPred Refl r0 (caTrans ca (lC rx rp) er) (MkPReidxPred fxy (MkSatPred r1 e1 pv))
                    )
                )
            )
            ( MkSubOkEnt
                ( MkSubEntails
                    c
                    ( \rx rp _ (MkSatAsmPred Refl r0 er (MkPReidxPred fxy (MkSatPred r1 e1 pv))) ->
                        case apply2 ca c rx rp of
                            Reveal _ Refl -> MkSatAsmPred Refl r0 (caTrans ca (lC rx rp) er) (MkSubReidx fxy (MkSatAsmPred Refl r1 e1 pv))
                    )
                )
            )

-- | Equivalence of existential quantifiers: @SubExists <=> PExistsPred@.
asmSubExistsEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SetFun i j okI okJ f ->
    PreEquiv
        (SubOkEnt a app eqv j okJ)
        (SubExists a app eqv k s i (:~:) (CodiscOkReal a i okI) j f phi)
        (PExistsPred a eqv i j okI f phi)
asmSubExistsEquivPA k s ca sf =
    let tpSub = asmCodiscSubTripos k s ca
        tpPA = realizabilityTripos k s ca
        hpI = trFiber tpSub @i @okI
        hpJSub = trFiber tpSub @j @okJ
        hpJPA = trFiber tpPA @j @okJ
        unitPA = trExistsAdjFwd tpPA sf MkPExistsGraph MkPReidxGraph (hpRefl hpJPA MkAllOk)
        unitSub = trExistsAdjFwd tpSub sf MkSubOkExistsGraph MkSubOkReidxGraph (hpRefl hpJSub MkAllOk)
        fwd =
            trExistsAdjBwd
                tpSub
                sf
                MkSubOkExistsGraph
                MkSubOkReidxGraph
                (hpTrans hpI (pEntailsToSubOk k s ca unitPA) (preBwd (asmSubReidxEquivPA k s ca)))
        bwd =
            pEntailsToSubOk
                k
                s
                ca
                ( trExistsAdjBwd
                    tpPA
                    sf
                    MkPExistsGraph
                    MkPReidxGraph
                    (subOkToPEntails k s ca (hpTrans hpI unitSub (preFwd (asmSubReidxEquivPA k s ca))))
                )
     in MkPreEquiv fwd bwd

-- | Equivalence of universal quantifiers: @SubForall <=> PForallPred@.
asmSubForallEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    SetFun i j okI okJ f ->
    PreEquiv
        (SubOkEnt a app eqv j okJ)
        (SubForall a app eqv i (:~:) (CodiscOkReal a i okI) j f phi)
        (PForallPred a eqv i j okI f phi)
asmSubForallEquivPA k s ca sf =
    let tpSub = asmCodiscSubTripos k s ca
        tpPA = realizabilityTripos k s ca
        hpI = trFiber tpSub @i @okI
        hpJSub = trFiber tpSub @j @okJ
        hpJPA = trFiber tpPA @j @okJ
        counitSub = trForallAdjFwd tpSub sf MkSubOkForallGraph MkSubOkReidxGraph (hpRefl hpJSub MkAllOk)
        counitPA = trForallAdjFwd tpPA sf MkPForallGraph MkPReidxGraph (hpRefl hpJPA MkAllOk)
        fwd =
            pEntailsToSubOk
                k
                s
                ca
                ( trForallAdjBwd
                    tpPA
                    sf
                    MkPForallGraph
                    MkPReidxGraph
                    (subOkToPEntails k s ca (hpTrans hpI (preBwd (asmSubReidxEquivPA k s ca)) counitSub))
                )
        bwd =
            trForallAdjBwd
                tpSub
                sf
                MkSubOkForallGraph
                MkSubOkReidxGraph
                (hpTrans hpI (preFwd (asmSubReidxEquivPA k s ca)) (pEntailsToSubOk k s ca counitPA))
     in MkPreEquiv fwd bwd

{- | Packaged tripos equivalence between the codiscrete sub-assembly tripos
@Sub_(Asm(A)) . nabla@ and the PCA realizability tripos @P_A@.
-}
type TriposEquivAsmPA ::
    forall (a :: Type) ->
    forall {m :: Matchability}.
    (a %m -> a %m -> a) ->
    a ->
    a ->
    (a -> a -> Type) ->
    Type
data TriposEquivAsmPA a app k s eqv where
    MkTriposEquivAsmPA ::
        forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (k :: a) (s :: a) (eqv :: a -> a -> Type).
        { teAsmTripos ::
            Tripos
                (RTPred a)
                (SubOkEnt a app eqv)
                (SubOkMeetGraph a app eqv k s)
                (SubOkImpGraph a app eqv)
                (SubOkReidxGraph a eqv)
                (SubOkExistsGraph a app eqv k s)
                (SubOkForallGraph a app eqv)
                (PTrPred a)
        , tePATripos ::
            Tripos
                (RTPred a)
                (PEntails a app eqv)
                (PMeetGraph a app k s eqv)
                (PImpGraph a app eqv)
                (PReidxGraph a eqv)
                (PExistsGraph a eqv)
                (PForallGraph a eqv)
                (PTrPred a)
        , tePAToSub ::
            forall (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
            PEntails a app eqv i okI phi psi ->
            SubOkEnt a app eqv i okI phi psi
        , teSubToPA ::
            forall (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
            SubOkEnt a app eqv i okI phi psi ->
            PEntails a app eqv i okI phi psi
        , teTopEquiv ::
            forall (i :: Type) (okI :: i -> Type).
            PreEquiv (SubOkEnt a app eqv i okI) (SubTop a i) (PTopPred a i)
        , teBotEquiv ::
            forall (i :: Type) (okI :: i -> Type).
            PreEquiv (SubOkEnt a app eqv i okI) (SubBot a i) (PBotPred a i)
        , teMeetEquiv ::
            forall (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
            PreEquiv (SubOkEnt a app eqv i okI) (SubAnd a app eqv k s i (:~:) phi psi) (PMeetPred a @m app k s eqv i phi psi)
        , teJoinEquiv ::
            forall (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
            PreEquiv (SubOkEnt a app eqv i okI) (SubOr a app eqv k s i (:~:) phi psi) (PJoinPred a @m app k s eqv i phi psi)
        , teImpEquiv ::
            forall (i :: Type) (okI :: i -> Type) (phi :: TPred (RTPred a) i) (psi :: TPred (RTPred a) i).
            PreEquiv (SubOkEnt a app eqv i okI) (SubImp a app eqv i (:~:) phi psi) (PImpPred a @m app eqv i phi psi)
        , teReidxEquiv ::
            forall (i :: Type) (j :: Type) (okI :: i -> Type) (f :: i -> j -> Type) (psi :: TPred (RTPred a) j).
            PreEquiv (SubOkEnt a app eqv i okI) (SubReidx a eqv i j (:~:) f psi) (PReidxPred a eqv i j f psi)
        , teExistsEquiv ::
            forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
            SetFun i j okI okJ f ->
            PreEquiv (SubOkEnt a app eqv j okJ) (SubExists a app eqv k s i (:~:) (CodiscOkReal a i okI) j f phi) (PExistsPred a eqv i j okI f phi)
        , teForallEquiv ::
            forall (i :: Type) (j :: Type) (okI :: i -> Type) (okJ :: j -> Type) (f :: i -> j -> Type) (phi :: TPred (RTPred a) i).
            SetFun i j okI okJ f ->
            PreEquiv (SubOkEnt a app eqv j okJ) (SubForall a app eqv i (:~:) (CodiscOkReal a i okI) j f phi) (PForallPred a eqv i j okI f phi)
        } ->
        TriposEquivAsmPA a app k s eqv

-- | Construct the full tripos equivalence @Sub_(Asm(A)) . nabla ~= P_A@ for any total combinatory algebra.
asmSubTriposEquivPA ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriposEquivAsmPA a app k s eqv
asmSubTriposEquivPA k s ca =
    MkTriposEquivAsmPA
        { teAsmTripos = asmCodiscSubTripos k s ca
        , tePATripos = realizabilityTripos k s ca
        , tePAToSub = pEntailsToSubOk k s ca
        , teSubToPA = subOkToPEntails k s ca
        , teTopEquiv = asmSubTopEquivPA k s ca
        , teBotEquiv = asmSubBotEquivPA k s ca
        , teMeetEquiv = asmSubMeetEquivPA k s ca
        , teJoinEquiv = asmSubJoinEquivPA k s ca
        , teImpEquiv = asmSubImpEquivPA k s ca
        , teReidxEquiv = asmSubReidxEquivPA k s ca
        , teExistsEquiv = asmSubExistsEquivPA k s ca
        , teForallEquiv = asmSubForallEquivPA k s ca
        }

-- ---------------------------------------------------------------------------
-- 4. Set[Sub_(Asm(A)) . nabla] topos, LCCC, and isomorphism with Set[P_A] ~= RT(A)
-- ---------------------------------------------------------------------------

-- | Power-set currying for @Sub_(Asm(A)) . nabla@, reusing 'RTCurryRel'.
asmSubPowerCarrier ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    HasPowerCarrier
        (RTPred a)
        (SubOkEnt a app eqv)
        (SubOkMeetGraph a app eqv k s)
        (SubOkImpGraph a app eqv)
        (SubOkReidxGraph a eqv)
        (SubOkExistsGraph a app eqv k s)
        (SubOkForallGraph a app eqv)
        (PTrPred a)
        (RTCurryRel a)
asmSubPowerCarrier k s ca =
    let pcPA = realizabilityPowerCarrier k s ca
     in MkHasPowerCarrier
            { pcCurryFun = pcCurryFun pcPA
            , pcBeta = \MkSubOkReidxGraph MkSubOkReidxGraph ->
                case mkArg22C k s ca of
                    MkArg22C c lC ->
                        MkPreEquiv
                            ( MkSubOkEnt
                                ( MkSubEntails
                                    c
                                    ( \rx rp _ (MkSatAsmPred Refl _ er (MkSubReidx (MkPairMapRel MkIdRel MkRTCurryRel) (MkSatAsmPred Refl _ e1 (MkSubReidx MkEvalPredRel (MkSatAsmPred Refl r2 e2 (MkPTrPred (MkRTSlice h))))))) ->
                                        case apply2 ca c rx rp of
                                            Reveal _ Refl -> MkSatAsmPred Refl r2 (caTrans ca (lC rx rp) (caTrans ca er (caTrans ca e1 e2))) h
                                    )
                                )
                            )
                            ( MkSubOkEnt
                                ( MkSubEntails
                                    c
                                    ( \rx rp (MkCodiscOkReal (MkPairOk _ _)) (MkSatAsmPred Refl r0 er h) ->
                                        case apply2 ca c rx rp of
                                            Reveal _ Refl ->
                                                MkSatAsmPred
                                                    Refl
                                                    r0
                                                    (caTrans ca (lC rx rp) er)
                                                    (MkSubReidx (MkPairMapRel MkIdRel MkRTCurryRel) (MkSatAsmPred Refl r0 (caRefl ca r0) (MkSubReidx MkEvalPredRel (MkSatAsmPred Refl r0 (caRefl ca r0) (MkPTrPred (MkRTSlice h))))))
                                    )
                                )
                            )
            }

-- | Elementary topos @Set[Sub_(Asm(A)) . nabla]@ induced by @Asm(A)@'s codiscrete subobject tripos.
asmSubTriposTopos ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriposTopos
        (RTPred a)
        (SubOkEnt a app eqv)
        (SubOkMeetGraph a app eqv k s)
        (SubOkImpGraph a app eqv)
        (SubOkReidxGraph a eqv)
        (SubOkExistsGraph a app eqv k s)
        (SubOkForallGraph a app eqv)
        (PTrPred a)
        (RTCurryRel a)
asmSubTriposTopos k s ca = triposToTopos (asmCodiscSubTripos k s ca) (asmSubPowerCarrier k s ca)

-- | Locally cartesian closed category @Set[Sub_(Asm(A)) . nabla]@.
asmSubTriposLCCC ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriposLCCC
        (RTPred a)
        (SubOkEnt a app eqv)
        (SubOkMeetGraph a app eqv k s)
        (SubOkImpGraph a app eqv)
        (SubOkReidxGraph a eqv)
        (SubOkExistsGraph a app eqv k s)
        (SubOkForallGraph a app eqv)
        (PTrPred a)
        (RTCurryRel a)
asmSubTriposLCCC k s ca = triposToLCCC (asmCodiscSubTripos k s ca) (asmSubPowerCarrier k s ca)

-- | Transport a binary meet of reindexed predicates from @P_A@ to @Sub_(Asm(A)) . nabla@ entailment.
subMeetReidxBridge ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (t :: Type) (j1 :: Type) (j2 :: Type) (okT :: t -> Type) (f1 :: t -> j1 -> Type) (f2 :: t -> j2 -> Type) (p1 :: TPred (RTPred a) j1) (p2 :: TPred (RTPred a) j2).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    PreEquiv
        (SubOkEnt a app eqv t okT)
        (SubAnd a app eqv k s t (:~:) (SubReidx a eqv t j1 (:~:) f1 p1) (SubReidx a eqv t j2 (:~:) f2 p2))
        (PMeetPred a @m app k s eqv t (PReidxPred a eqv t j1 f1 p1) (PReidxPred a eqv t j2 f2 p2))
subMeetReidxBridge k s ca =
    let hpSub = asmCodiscSubHeytingPreorder @a @app @eqv @t @okT k s ca
        eq1 = asmSubReidxEquivPA @a @app @eqv @t @j1 @okT @f1 @p1 k s ca
        eq2 = asmSubReidxEquivPA @a @app @eqv @t @j2 @okT @f2 @p2 k s ca
        mS = hpMeetSpec hpSub (MkSubOkMeetGraph @a @app @eqv @k @s @t @okT @(SubReidx a eqv t j1 (:~:) f1 p1) @(SubReidx a eqv t j2 (:~:) f2 p2))
        mP = hpMeetSpec hpSub (MkSubOkMeetGraph @a @app @eqv @k @s @t @okT @(PReidxPred a eqv t j1 f1 p1) @(PReidxPred a eqv t j2 f2 p2))
        step1 =
            MkPreEquiv
                (meetUniv mP MkAllOk (hpTrans hpSub (meetProjL mS) (preFwd eq1)) (hpTrans hpSub (meetProjR mS) (preFwd eq2)))
                (meetUniv mS MkAllOk (hpTrans hpSub (meetProjL mP) (preBwd eq1)) (hpTrans hpSub (meetProjR mP) (preBwd eq2)))
     in preEquivTrans hpSub step1 (asmSubMeetEquivPA k s ca)

-- | Object map @Set[Sub_(Asm(A)) . nabla] -> Set[P_A]@ (identity on carrier and PER).
asmSubToPAObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriObj (RTPred a) (SubOkEnt a app eqv) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) x okX eqX ->
    TriObj (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) x okX eqX
asmSubToPAObj k s ca (MkTriObj symS transS) =
    let hpPair = asmCodiscSubHeytingPreorder @a @app @eqv @(TriPair x x) @(PairOk x x okX okX) k s ca
        hpTrip = asmCodiscSubHeytingPreorder @a @app @eqv @(TriTriple x x x) @(TripleOk x x x okX okX okX) k s ca
     in MkTriObj
            { toSym = \MkPReidxGraph ->
                subOkToPEntails k s ca (hpTrans hpPair (symS MkSubOkReidxGraph) (preFwd (asmSubReidxEquivPA k s ca)))
            , toTrans = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                subOkToPEntails
                    k
                    s
                    ca
                    ( hpTrans
                        hpTrip
                        (preBwd (subMeetReidxBridge k s ca))
                        (hpTrans hpTrip (transS MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph) (preFwd (asmSubReidxEquivPA k s ca)))
                    )
            }

-- | Object map @Set[P_A] -> Set[Sub_(Asm(A)) . nabla]@ (strict inverse of 'asmSubToPAObj').
paToAsmSubObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriObj (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) x okX eqX ->
    TriObj (RTPred a) (SubOkEnt a app eqv) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) x okX eqX
paToAsmSubObj k s ca (MkTriObj symP transP) =
    let hpPair = asmCodiscSubHeytingPreorder @a @app @eqv @(TriPair x x) @(PairOk x x okX okX) k s ca
        hpTrip = asmCodiscSubHeytingPreorder @a @app @eqv @(TriTriple x x x) @(TripleOk x x x okX okX okX) k s ca
     in MkTriObj
            { toSym = \MkSubOkReidxGraph ->
                hpTrans hpPair (pEntailsToSubOk k s ca (symP MkPReidxGraph)) (preBwd (asmSubReidxEquivPA k s ca))
            , toTrans = \MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph ->
                hpTrans
                    hpTrip
                    (preFwd (subMeetReidxBridge k s ca))
                    (hpTrans hpTrip (pEntailsToSubOk k s ca (transP MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph)) (preBwd (asmSubReidxEquivPA k s ca)))
            }

-- | Morphism map @Set[Sub_(Asm(A)) . nabla] -> Set[P_A]@ (identity on functional relation).
asmSubToPAMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) (relF :: TPred (RTPred a) (TriPair x y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMor (RTPred a) (SubOkEnt a app eqv) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) (SubOkExistsGraph a app eqv k s) x okX eqX y okY eqY relF ->
    TriMor (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x okX eqX y okY eqY relF
asmSubToPAMor k s ca (MkTriMor domS codS slS srS extLS extRS svS totS) =
    let hpXY = asmCodiscSubHeytingPreorder @a @app @eqv @(TriPair x y) @(PairOk x y okX okY) k s ca
        hpXXY = asmCodiscSubHeytingPreorder @a @app @eqv @(TriTriple x x y) @(TripleOk x x y okX okX okY) k s ca
        hpXYY = asmCodiscSubHeytingPreorder @a @app @eqv @(TriTriple x y y) @(TripleOk x y y okX okY okY) k s ca
        hpX = asmCodiscSubHeytingPreorder @a @app @eqv @x @okX k s ca
     in MkTriMor
            { tmDom = asmSubToPAObj k s ca domS
            , tmCod = asmSubToPAObj k s ca codS
            , tmStrictL = \MkPReidxGraph ->
                subOkToPEntails k s ca (hpTrans hpXY (slS MkSubOkReidxGraph) (preFwd (asmSubReidxEquivPA k s ca)))
            , tmStrictR = \MkPReidxGraph ->
                subOkToPEntails k s ca (hpTrans hpXY (srS MkSubOkReidxGraph) (preFwd (asmSubReidxEquivPA k s ca)))
            , tmExtL = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                subOkToPEntails
                    k
                    s
                    ca
                    ( hpTrans
                        hpXXY
                        (preBwd (subMeetReidxBridge k s ca))
                        (hpTrans hpXXY (extLS MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph) (preFwd (asmSubReidxEquivPA k s ca)))
                    )
            , tmExtR = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                subOkToPEntails
                    k
                    s
                    ca
                    ( hpTrans
                        hpXYY
                        (preBwd (subMeetReidxBridge k s ca))
                        (hpTrans hpXYY (extRS MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph) (preFwd (asmSubReidxEquivPA k s ca)))
                    )
            , tmSingleVal = \MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph ->
                subOkToPEntails
                    k
                    s
                    ca
                    ( hpTrans
                        hpXYY
                        (preBwd (subMeetReidxBridge k s ca))
                        (hpTrans hpXYY (svS MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph) (preFwd (asmSubReidxEquivPA k s ca)))
                    )
            , tmTotal = \MkPReidxGraph MkPExistsGraph ->
                subOkToPEntails
                    k
                    s
                    ca
                    ( hpTrans
                        hpX
                        (preBwd (asmSubReidxEquivPA k s ca))
                        (hpTrans hpX (totS MkSubOkReidxGraph MkSubOkExistsGraph) (preFwd (asmSubExistsEquivPA k s ca (fstSetFun @x @y @okX @okY))))
                    )
            }

-- | Morphism map @Set[P_A] -> Set[Sub_(Asm(A)) . nabla]@ (strict inverse of 'asmSubToPAMor').
paToAsmSubMor ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) (relF :: TPred (RTPred a) (TriPair x y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMor (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x okX eqX y okY eqY relF ->
    TriMor (RTPred a) (SubOkEnt a app eqv) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) (SubOkExistsGraph a app eqv k s) x okX eqX y okY eqY relF
paToAsmSubMor k s ca (MkTriMor domP codP slP srP extLP extRP svP totP) =
    let hpXY = asmCodiscSubHeytingPreorder @a @app @eqv @(TriPair x y) @(PairOk x y okX okY) k s ca
        hpXXY = asmCodiscSubHeytingPreorder @a @app @eqv @(TriTriple x x y) @(TripleOk x x y okX okX okY) k s ca
        hpXYY = asmCodiscSubHeytingPreorder @a @app @eqv @(TriTriple x y y) @(TripleOk x y y okX okY okY) k s ca
        hpX = asmCodiscSubHeytingPreorder @a @app @eqv @x @okX k s ca
     in MkTriMor
            { tmDom = paToAsmSubObj k s ca domP
            , tmCod = paToAsmSubObj k s ca codP
            , tmStrictL = \MkSubOkReidxGraph ->
                hpTrans hpXY (pEntailsToSubOk k s ca (slP MkPReidxGraph)) (preBwd (asmSubReidxEquivPA k s ca))
            , tmStrictR = \MkSubOkReidxGraph ->
                hpTrans hpXY (pEntailsToSubOk k s ca (srP MkPReidxGraph)) (preBwd (asmSubReidxEquivPA k s ca))
            , tmExtL = \MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph ->
                hpTrans
                    hpXXY
                    (preFwd (subMeetReidxBridge k s ca))
                    (hpTrans hpXXY (pEntailsToSubOk k s ca (extLP MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph)) (preBwd (asmSubReidxEquivPA k s ca)))
            , tmExtR = \MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph ->
                hpTrans
                    hpXYY
                    (preFwd (subMeetReidxBridge k s ca))
                    (hpTrans hpXYY (pEntailsToSubOk k s ca (extRP MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph)) (preBwd (asmSubReidxEquivPA k s ca)))
            , tmSingleVal = \MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph ->
                hpTrans
                    hpXYY
                    (preFwd (subMeetReidxBridge k s ca))
                    (hpTrans hpXYY (pEntailsToSubOk k s ca (svP MkPReidxGraph MkPReidxGraph MkPReidxGraph MkPMeetGraph)) (preBwd (asmSubReidxEquivPA k s ca)))
            , tmTotal = \MkSubOkReidxGraph MkSubOkExistsGraph ->
                hpTrans
                    hpX
                    (preFwd (asmSubReidxEquivPA k s ca))
                    (hpTrans hpX (pEntailsToSubOk k s ca (totP MkPReidxGraph MkPExistsGraph)) (preBwd (asmSubExistsEquivPA k s ca (fstSetFun @x @y @okX @okY))))
            }

-- | @Set[Sub_(Asm(A)) . nabla] -> Set[P_A]@ preserves morphism equality.
asmSubToPAPreservesEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (y :: Type) (okY :: y -> Type) (relF :: TPred (RTPred a) (TriPair x y)) (relG :: TPred (RTPred a) (TriPair x y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMorEq (RTPred a) (SubOkEnt a app eqv) x okX y okY relF relG ->
    TriMorEq (RTPred a) (PEntails a app eqv) x okX y okY relF relG
asmSubToPAPreservesEq k s ca (MkPreEquiv lr rl) =
    MkPreEquiv (subOkToPEntails k s ca lr) (subOkToPEntails k s ca rl)

-- | @Set[P_A] -> Set[Sub_(Asm(A)) . nabla]@ preserves morphism equality.
paToAsmSubPreservesEq ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (y :: Type) (okY :: y -> Type) (relF :: TPred (RTPred a) (TriPair x y)) (relG :: TPred (RTPred a) (TriPair x y)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMorEq (RTPred a) (PEntails a app eqv) x okX y okY relF relG ->
    TriMorEq (RTPred a) (SubOkEnt a app eqv) x okX y okY relF relG
paToAsmSubPreservesEq k s ca (MkPreEquiv lr rl) =
    MkPreEquiv (pEntailsToSubOk k s ca lr) (pEntailsToSubOk k s ca rl)

-- | @Set[Sub_(Asm(A)) . nabla] -> Set[P_A]@ preserves identity morphisms strictly.
asmSubToPAPreservesId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMorEq (RTPred a) (PEntails a app eqv) x okX x okX eqX eqX
asmSubToPAPreservesId k s ca =
    let hp = trFiber (realizabilityTripos k s ca) @(TriPair x x) @(PairOk x x okX okX)
     in MkPreEquiv (hpRefl hp MkAllOk) (hpRefl hp MkAllOk)

-- | @Set[P_A] -> Set[Sub_(Asm(A)) . nabla]@ preserves identity morphisms strictly.
paToAsmSubPreservesId ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriMorEq (RTPred a) (SubOkEnt a app eqv) x okX x okX eqX eqX
paToAsmSubPreservesId k s ca =
    let hp = asmCodiscSubHeytingPreorder @a @app @eqv @(TriPair x x) @(PairOk x x okX okX) k s ca
     in MkPreEquiv (hpRefl hp MkAllOk) (hpRefl hp MkAllOk)

-- | @Set[Sub_(Asm(A)) . nabla] -> Set[P_A]@ preserves relational composition up to bi-entailment.
asmSubToPAPreservesComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (y :: Type)
        (z :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (okZ :: z -> Type)
        (relF :: TPred (RTPred a) (TriPair x y))
        (relG :: TPred (RTPred a) (TriPair y z))
        (f12S :: TPred (RTPred a) (TriTriple x y z))
        (g23S :: TPred (RTPred a) (TriTriple x y z))
        (fgS :: TPred (RTPred a) (TriTriple x y z))
        (compS :: TPred (RTPred a) (TriPair x z))
        (f12P :: TPred (RTPred a) (TriTriple x y z))
        (g23P :: TPred (RTPred a) (TriTriple x y z))
        (fgP :: TPred (RTPred a) (TriTriple x y z))
        (compP :: TPred (RTPred a) (TriPair x z)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriCompSpec (RTPred a) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) (SubOkExistsGraph a app eqv k s) x y z okX okY okZ relF relG f12S g23S fgS compS ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x y z okX okY okZ relF relG f12P g23P fgP compP ->
    TriMorEq (RTPred a) (PEntails a app eqv) x okX z okZ compS compP
asmSubToPAPreservesComp k s ca (MkTriCompSpec MkSubOkReidxGraph MkSubOkReidxGraph MkSubOkMeetGraph MkSubOkExistsGraph) (MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph) =
    let tpSub = asmCodiscSubTripos k s ca
        tpPA = realizabilityTripos k s ca
        hpXZSub = trFiber tpSub @(TriPair x z) @(PairOk x z okX okZ)
        hpXYZSub = trFiber tpSub @(TriTriple x y z) @(TripleOk x y z okX okY okZ)
        hpXZPA = trFiber tpPA @(TriPair x z) @(PairOk x z okX okZ)
        p13 = proj13SetFun @x @y @z @okX @okY @okZ
        mBridge = subMeetReidxBridge @a @app @eqv @(TriTriple x y z) @(TriPair x y) @(TriPair y z) @(TripleOk x y z okX okY okZ) @(Proj12Rel x y z) @(Proj23Rel x y z) @relF @relG k s ca
        -- Step 1: SubExists p13 fgS <=> SubExists p13 fgP
        step1Fwd =
            trExistsAdjBwd
                tpSub
                p13
                MkSubOkExistsGraph
                MkSubOkReidxGraph
                (hpTrans hpXYZSub (preFwd mBridge) (trExistsAdjFwd tpSub p13 MkSubOkExistsGraph MkSubOkReidxGraph (hpRefl hpXZSub MkAllOk)))
        step1Bwd =
            trExistsAdjBwd
                tpSub
                p13
                MkSubOkExistsGraph
                MkSubOkReidxGraph
                (hpTrans hpXYZSub (preBwd mBridge) (trExistsAdjFwd tpSub p13 MkSubOkExistsGraph MkSubOkReidxGraph (hpRefl hpXZSub MkAllOk)))
        -- Step 2: SubExists p13 fgP <=> PExistsPred p13 fgP
        step2 = asmSubExistsEquivPA k s ca p13
     in preEquivTrans hpXZPA (asmSubToPAPreservesEq k s ca (MkPreEquiv step1Fwd step1Bwd)) (asmSubToPAPreservesEq k s ca step2)

-- | @Set[P_A] -> Set[Sub_(Asm(A)) . nabla]@ preserves relational composition up to bi-entailment.
paToAsmSubPreservesComp ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (y :: Type)
        (z :: Type)
        (okX :: x -> Type)
        (okY :: y -> Type)
        (okZ :: z -> Type)
        (relF :: TPred (RTPred a) (TriPair x y))
        (relG :: TPred (RTPred a) (TriPair y z))
        (f12P :: TPred (RTPred a) (TriTriple x y z))
        (g23P :: TPred (RTPred a) (TriTriple x y z))
        (fgP :: TPred (RTPred a) (TriTriple x y z))
        (compP :: TPred (RTPred a) (TriPair x z))
        (f12S :: TPred (RTPred a) (TriTriple x y z))
        (g23S :: TPred (RTPred a) (TriTriple x y z))
        (fgS :: TPred (RTPred a) (TriTriple x y z))
        (compS :: TPred (RTPred a) (TriPair x z)).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    TriCompSpec (RTPred a) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) (PExistsGraph a eqv) x y z okX okY okZ relF relG f12P g23P fgP compP ->
    TriCompSpec (RTPred a) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) (SubOkExistsGraph a app eqv k s) x y z okX okY okZ relF relG f12S g23S fgS compS ->
    TriMorEq (RTPred a) (SubOkEnt a app eqv) x okX z okZ compP compS
paToAsmSubPreservesComp k s ca spP spS =
    preEquivSym (paToAsmSubPreservesEq k s ca (asmSubToPAPreservesComp k s ca spS spP))

-- | Direct embedding of any assembly @AsmSet@ into @Set[P_A]@ via @Asm(A) -> RT(A) -> Set[P_A]@.
asmSetToTriObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    TriObj (RTPred a) (PEntails a app eqv) (PMeetGraph a app k s eqv) (PReidxGraph a eqv) x (AllOk x) (RTToTriEq a x (AsmSetToRTEq a x eqX relX))
asmSetToTriObj k s ca setX = rtSetToTriObj k s ca (asmSetToRTObj k s ca setX)

-- | Direct embedding of any assembly @AsmSet@ into @Set[Sub_(Asm(A)) . nabla]@.
asmSetToAsmSubTriObj ::
    forall (a :: Type) {m :: Matchability} (app :: a %m -> a %m -> a) (eqv :: a -> a -> Type) (x :: Type) (eqX :: x -> x -> Type) (relX :: x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    AsmSet a eqv x eqX relX ->
    TriObj (RTPred a) (SubOkEnt a app eqv) (SubOkMeetGraph a app eqv k s) (SubOkReidxGraph a eqv) x (AllOk x) (RTToTriEq a x (AsmSetToRTEq a x eqX relX))
asmSetToAsmSubTriObj k s ca setX = paToAsmSubObj k s ca (asmSetToTriObj k s ca setX)

-- ---------------------------------------------------------------------------
-- 5. Lifting RT(B) -> RT(A) geometric morphisms to Set[P_B] -> Set[P_A]
-- ---------------------------------------------------------------------------

-- | Lift any isomorphism 'RTIso' in @RT(A)@ directly to a 'TriIso' in @Set[P_A]@.
rtIsoToTriIso ::
    forall
        (a :: Type)
        {m :: Matchability}
        (app :: a %m -> a %m -> a)
        (eqv :: a -> a -> Type)
        (x :: Type)
        (eqX :: x -> x -> a -> Type)
        (y :: Type)
        (eqY :: y -> y -> a -> Type)
        (fwd :: x -> y -> a -> Type)
        (bwd :: y -> x -> a -> Type).
    foreach (k :: a) (s :: a) ->
    IsCombinatoryAlgebra a app k s eqv ->
    RTIso a app eqv k s x eqX y eqY fwd bwd ->
    TriIso
        (RTPred a)
        (PEntails a app eqv)
        (PMeetGraph a app k s eqv)
        (PReidxGraph a eqv)
        (PExistsGraph a eqv)
        x
        (AllOk x)
        (RTToTriEq a x eqX)
        y
        (AllOk y)
        (RTToTriEq a y eqY)
        (RTToTriRel a x y fwd)
        (RTToTriRel a y x bwd)
        (PReidxPred a eqv (TriTriple x y x) (TriPair x y) (Proj12Rel x y x) (RTToTriRel a x y fwd))
        (PReidxPred a eqv (TriTriple x y x) (TriPair y x) (Proj23Rel x y x) (RTToTriRel a y x bwd))
        (PMeetPred a @m app k s eqv (TriTriple x y x) (PReidxPred a eqv (TriTriple x y x) (TriPair x y) (Proj12Rel x y x) (RTToTriRel a x y fwd)) (PReidxPred a eqv (TriTriple x y x) (TriPair y x) (Proj23Rel x y x) (RTToTriRel a y x bwd)))
        (PExistsPred a eqv (TriTriple x y x) (TriPair x x) (TripleOk x y x (AllOk x) (AllOk y) (AllOk x)) (Proj13Rel x y x) (PMeetPred a @m app k s eqv (TriTriple x y x) (PReidxPred a eqv (TriTriple x y x) (TriPair x y) (Proj12Rel x y x) (RTToTriRel a x y fwd)) (PReidxPred a eqv (TriTriple x y x) (TriPair y x) (Proj23Rel x y x) (RTToTriRel a y x bwd))))
        (PReidxPred a eqv (TriTriple y x y) (TriPair y x) (Proj12Rel y x y) (RTToTriRel a y x bwd))
        (PReidxPred a eqv (TriTriple y x y) (TriPair x y) (Proj23Rel y x y) (RTToTriRel a x y fwd))
        (PMeetPred a @m app k s eqv (TriTriple y x y) (PReidxPred a eqv (TriTriple y x y) (TriPair y x) (Proj12Rel y x y) (RTToTriRel a y x bwd)) (PReidxPred a eqv (TriTriple y x y) (TriPair x y) (Proj23Rel y x y) (RTToTriRel a x y fwd)))
        (PExistsPred a eqv (TriTriple y x y) (TriPair y y) (TripleOk y x y (AllOk y) (AllOk x) (AllOk y)) (Proj13Rel y x y) (PMeetPred a @m app k s eqv (TriTriple y x y) (PReidxPred a eqv (TriTriple y x y) (TriPair y x) (Proj12Rel y x y) (RTToTriRel a y x bwd)) (PReidxPred a eqv (TriTriple y x y) (TriPair x y) (Proj23Rel y x y) (RTToTriRel a x y fwd))))
rtIsoToTriIso k s ca (MkRTIso morFwd morBwd eqL eqR) =
    let tp = realizabilityTripos k s ca
        hpXX = trFiber tp @(TriPair x x) @(PairOk x x (AllOk x) (AllOk x))
        hpYY = trFiber tp @(TriPair y y) @(PairOk y y (AllOk y) (AllOk y))
        spGF = MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph
        spFG = MkTriCompSpec MkPReidxGraph MkPReidxGraph MkPMeetGraph MkPExistsGraph
        leftInv =
            preEquivTrans
                hpXX
                (preEquivSym (rtToTriPreservesComp k s ca morFwd morBwd spGF))
                (preEquivTrans hpXX (rtToTriPreservesEq ca eqL) (rtToTriPreservesId k s ca))
        rightInv =
            preEquivTrans
                hpYY
                (preEquivSym (rtToTriPreservesComp k s ca morBwd morFwd spFG))
                (preEquivTrans hpYY (rtToTriPreservesEq ca eqR) (rtToTriPreservesId k s ca))
     in MkTriIso
            { tiFwd = rtMorToTriMor k s ca morFwd
            , tiBwd = rtMorToTriMor k s ca morBwd
            , tiCompGF = spGF
            , tiCompFG = spFG
            , tiLeftInv = leftInv
            , tiRightInv = rightInv
            }

{- | Geometric morphism bridge between tripos-to-topos categories
@Set[P_B] -> Set[P_A]@ induced by an 'RTGeometricMorphism' @RT(B) -> RT(A)@
transported through the equivalences @Set[P_A] ~= RT(A)@ and @Set[P_B] ~= RT(B)@.
-}
type TriposGeomBridge ::
    forall (a :: Type) (b :: Type) ->
    forall {m :: Matchability} {n :: Matchability}.
    (a %m -> a %m -> a) ->
    (a -> a -> Type) ->
    a ->
    a ->
    (b %n -> b %n -> b) ->
    (b -> b -> Type) ->
    b ->
    b ->
    (a -> b -> Type) ->
    b ->
    Type
data TriposGeomBridge a b appA eqA kA sA appB eqB kB sB gamma eps where
    MkTriposGeomBridge ::
        forall
            (a :: Type)
            (b :: Type)
            {m :: Matchability}
            {n :: Matchability}
            (appA :: a %m -> a %m -> a)
            (eqA :: a -> a -> Type)
            (kA :: a)
            (sA :: a)
            (appB :: b %n -> b %n -> b)
            (eqB :: b -> b -> Type)
            (kB :: b)
            (sB :: b)
            (gamma :: a -> b -> Type)
            (eps :: b).
        { tgbRTGeom :: RTGeometricMorphism a b appA eqA kA sA appB eqB kB sB gamma eps
        , tgbInvObj ::
            forall (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)).
            TriObj (RTPred a) (PEntails a appA eqA) (PMeetGraph a appA kA sA eqA) (PReidxGraph a eqA) x okX eqX ->
            TriObj (RTPred b) (PEntails b appB eqB) (PMeetGraph b appB kB sB eqB) (PReidxGraph b eqB) x (AllOk x) (RTToTriEq b x (MapRTRel a b eqB x x (TriToRTEq a eqA x okX eqX) gamma))
        , tgbInvMor ::
            forall (x :: Type) (okX :: x -> Type) (eqX :: TPred (RTPred a) (TriPair x x)) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred a) (TriPair y y)) (relF :: TPred (RTPred a) (TriPair x y)).
            TriMor (RTPred a) (PEntails a appA eqA) (PMeetGraph a appA kA sA eqA) (PReidxGraph a eqA) (PExistsGraph a eqA) x okX eqX y okY eqY relF ->
            TriMor
                (RTPred b)
                (PEntails b appB eqB)
                (PMeetGraph b appB kB sB eqB)
                (PReidxGraph b eqB)
                (PExistsGraph b eqB)
                x
                (AllOk x)
                (RTToTriEq b x (MapRTRel a b eqB x x (TriToRTEq a eqA x okX eqX) gamma))
                y
                (AllOk y)
                (RTToTriEq b y (MapRTRel a b eqB y y (TriToRTEq a eqA y okY eqY) gamma))
                (RTToTriRel b x y (MapRTRel a b eqB x y (TriToRTRel a eqA x okX y okY relF) gamma))
        , tgbDirObj ::
            forall (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred b) (TriPair y y)).
            TriObj (RTPred b) (PEntails b appB eqB) (PMeetGraph b appB kB sB eqB) (PReidxGraph b eqB) y okY eqY ->
            TriObj
                (RTPred a)
                (PEntails a appA eqA)
                (PMeetGraph a appA kA sA eqA)
                (PReidxGraph a eqA)
                (RTSing b y)
                (AllOk (RTSing b y))
                (RTToTriEq a (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) (TriToRTEq b eqB y okY eqY))))
        , tgbDirMor ::
            forall (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred b) (TriPair y y)) (z :: Type) (okZ :: z -> Type) (eqZ :: TPred (RTPred b) (TriPair z z)) (relG :: TPred (RTPred b) (TriPair y z)).
            TriMor (RTPred b) (PEntails b appB eqB) (PMeetGraph b appB kB sB eqB) (PReidxGraph b eqB) (PExistsGraph b eqB) y okY eqY z okZ eqZ relG ->
            TriMor
                (RTPred a)
                (PEntails a appA eqA)
                (PMeetGraph a appA kA sA eqA)
                (PReidxGraph a eqA)
                (PExistsGraph a eqA)
                (RTSing b y)
                (AllOk (RTSing b y))
                (RTToTriEq a (RTSing b y) (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) (TriToRTEq b eqB y okY eqY))))
                (RTSing b z)
                (AllOk (RTSing b z))
                (RTToTriEq a (RTSing b z) (DirectRel a b appB gamma eps (RTSing b z) (RTSing b z) (RTExpEq b appB eqB kB sB RTUnit z (RTTermEq b) (TriToRTEq b eqB z okZ eqZ))))
                ( RTToTriRel
                    a
                    (RTSing b y)
                    (RTSing b z)
                    ( GeomTransposeRel
                        a
                        b
                        appA
                        appB
                        eqB
                        kA
                        sA
                        kB
                        sB
                        gamma
                        eps
                        (RTSing b y)
                        (DirectRel a b appB gamma eps (RTSing b y) (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) (TriToRTEq b eqB y okY eqY)))
                        z
                        (TriToRTEq b eqB z okZ eqZ)
                        ( RTComp
                            b
                            appB
                            kB
                            sB
                            (RTSing b y)
                            y
                            z
                            ( RTComp
                                b
                                appB
                                kB
                                sB
                                (RTSing b y)
                                (RTSing b y)
                                y
                                (DirectEpsRel a b appB eqB kB sB gamma eps y (TriToRTEq b eqB y okY eqY))
                                ( RTComp
                                    b
                                    appB
                                    kB
                                    sB
                                    (RTSing b y)
                                    (RTPair (RTSing b y) RTUnit)
                                    y
                                    (RTPairRel b appB kB sB (RTSing b y) (RTSing b y) RTUnit (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) (TriToRTEq b eqB y okY eqY)) (RTBangRel b (RTSing b y) (RTExpEq b appB eqB kB sB RTUnit y (RTTermEq b) (TriToRTEq b eqB y okY eqY))))
                                    (RTEvalRel b appB eqB kB sB RTUnit y (RTTermEq b) (TriToRTEq b eqB y okY eqY))
                                )
                            )
                            (TriToRTRel b eqB y okY z okZ relG)
                        )
                    )
                )
        , tgbPreservesTerm ::
            TriIso
                (RTPred b)
                (PEntails b appB eqB)
                (PMeetGraph b appB kB sB eqB)
                (PReidxGraph b eqB)
                (PExistsGraph b eqB)
                RTUnit
                (AllOk RTUnit)
                (RTToTriEq b RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma))
                RTUnit
                (AllOk RTUnit)
                (RTToTriEq b RTUnit (RTTermEq b))
                (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma))
                (RTToTriRel b RTUnit RTUnit (RTTermEq b))
                (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj12Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma)))
                (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj23Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (RTTermEq b)))
                (PMeetPred b @n appB kB sB eqB (TriTriple RTUnit RTUnit RTUnit) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj12Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma))) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj23Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (RTTermEq b))))
                (PExistsPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (TripleOk RTUnit RTUnit RTUnit (AllOk RTUnit) (AllOk RTUnit) (AllOk RTUnit)) (Proj13Rel RTUnit RTUnit RTUnit) (PMeetPred b @n appB kB sB eqB (TriTriple RTUnit RTUnit RTUnit) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj12Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma))) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj23Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (RTTermEq b)))))
                (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj12Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (RTTermEq b)))
                (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj23Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma)))
                (PMeetPred b @n appB kB sB eqB (TriTriple RTUnit RTUnit RTUnit) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj12Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (RTTermEq b))) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj23Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma))))
                (PExistsPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (TripleOk RTUnit RTUnit RTUnit (AllOk RTUnit) (AllOk RTUnit) (AllOk RTUnit)) (Proj13Rel RTUnit RTUnit RTUnit) (PMeetPred b @n appB kB sB eqB (TriTriple RTUnit RTUnit RTUnit) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj12Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (RTTermEq b))) (PReidxPred b eqB (TriTriple RTUnit RTUnit RTUnit) (TriPair RTUnit RTUnit) (Proj23Rel RTUnit RTUnit RTUnit) (RTToTriRel b RTUnit RTUnit (MapRTRel a b eqB RTUnit RTUnit (RTTermEq a) gamma)))))
        } ->
        TriposGeomBridge a b appA eqA kA sA appB eqB kB sB gamma eps

-- | Transport any 'RTGeometricMorphism' @RT(B) -> RT(A)@ onto @Set[P_B] -> Set[P_A]@.
rtGeomToTriposBridge ::
    forall
        (a :: Type)
        (b :: Type)
        {m :: Matchability}
        {n :: Matchability}
        (appA :: a %m -> a %m -> a)
        (eqA :: a -> a -> Type)
        (appB :: b %n -> b %n -> b)
        (eqB :: b -> b -> Type)
        (gamma :: a -> b -> Type)
        (eps :: b).
    foreach (kA :: a) (sA :: a) (kB :: b) (sB :: b) ->
    IsCombinatoryAlgebra a appA kA sA eqA ->
    IsCombinatoryAlgebra b appB kB sB eqB ->
    RTGeometricMorphism a b appA eqA kA sA appB eqB kB sB gamma eps ->
    TriposGeomBridge a b appA eqA kA sA appB eqB kB sB gamma eps
rtGeomToTriposBridge kA sA kB sB caA caB gm@(MkRTGeometricMorphism invObj invMor termIso _ _ _ dirObj counit transpose _ _ _) =
    MkTriposGeomBridge
        { tgbRTGeom = gm
        , tgbInvObj = \objX -> rtSetToTriObj kB sB caB (invObj (triObjToRTSet kA sA caA objX))
        , tgbInvMor = \morF -> rtMorToTriMor kB sB caB (invMor (triMorToRTMor kA sA caA morF))
        , tgbDirObj = \objY -> rtSetToTriObj kA sA caA (dirObj (triObjToRTSet kB sB caB objY))
        , tgbDirMor = \morG ->
            let rtG = triMorToRTMor kB sB caB morG
                rtY = rtMorDom rtG
                dirY = dirObj rtY
             in rtMorToTriMor kA sA caA (transpose dirY (compRT kB sB caB (counit rtY) rtG))
        , tgbPreservesTerm = rtIsoToTriIso kB sB caB termIso
        }

{- | Lowering geometric morphism @Set[P_{SK}] -> Set[P_{CombTerm}]@ lifted from
'skLoweringGeometricMorphism'.
-}
skLoweringTriposGeomBridge ::
    Exists
        ( TriposGeomBridge
            CombTerm
            CombTerm
            CApp
            CombConv
            (CComb CK)
            (CComb CS)
            CApp
            SKEq
            (CComb CK)
            (CComb CS)
            SKEq
        )
skLoweringTriposGeomBridge = case skLoweringGeometricMorphism of
    MkExists eps gm ->
        MkExists
            eps
            (rtGeomToTriposBridge (CComb CK) (CComb CS) (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra skIsCombinatoryAlgebra gm)

-- | Forward relation of 'skLoweringDirIso' on @TriObj@.
type SKLoweringDirFwd eps y okY eqY =
    GeomTransposeRel
        CombTerm
        CombTerm
        CApp
        CApp
        SKEq
        (CComb CK)
        (CComb CS)
        (CComb CK)
        (CComb CS)
        SKEq
        eps
        y
        (MapRTRel CombTerm CombTerm CombConv y y (TriToRTEq CombTerm SKEq y okY eqY) SKEq)
        y
        (TriToRTEq CombTerm SKEq y okY eqY)
        (RTAdjCounitRel CombTerm CombTerm CApp (CComb CK) (CComb CS) CombConv SKEq y (TriToRTEq CombTerm SKEq y okY eqY) SKEq SKEq)

-- | Backward relation of 'skLoweringDirIso' on @TriObj@.
type SKLoweringDirBwd eps y okY eqY =
    RTComp
        CombTerm
        CApp
        (CComb CK)
        (CComb CS)
        (RTSing CombTerm y)
        (RTSing CombTerm y)
        y
        (RTAdjUnitRel CombTerm CombTerm CApp (CComb CK) (CComb CS) CombConv SKEq (RTSing CombTerm y) (DirectRel CombTerm CombTerm CApp SKEq eps (RTSing CombTerm y) (RTSing CombTerm y) (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) (TriToRTEq CombTerm SKEq y okY eqY))) SKEq SKEq)
        ( MapRTRel
            CombTerm
            CombTerm
            CombConv
            (RTSing CombTerm y)
            y
            ( RTComp
                CombTerm
                CApp
                (CComb CK)
                (CComb CS)
                (RTSing CombTerm y)
                (RTSing CombTerm y)
                y
                (DirectEpsRel CombTerm CombTerm CApp SKEq (CComb CK) (CComb CS) SKEq eps y (TriToRTEq CombTerm SKEq y okY eqY))
                ( RTComp
                    CombTerm
                    CApp
                    (CComb CK)
                    (CComb CS)
                    (RTSing CombTerm y)
                    (RTPair (RTSing CombTerm y) RTUnit)
                    y
                    (RTPairRel CombTerm CApp (CComb CK) (CComb CS) (RTSing CombTerm y) (RTSing CombTerm y) RTUnit (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) (TriToRTEq CombTerm SKEq y okY eqY)) (RTBangRel CombTerm (RTSing CombTerm y) (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) (TriToRTEq CombTerm SKEq y okY eqY))))
                    (RTEvalRel CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) (TriToRTEq CombTerm SKEq y okY eqY))
                )
            )
            SKEq
        )

{- | Regularity comparison (Faber and van Oosten Corollary 1.12) lifted to
@Set[P_{CombTerm}]@: for every object @Y@ of @Set[P_{SK}]@, the direct image
@F_*(Y)@ is canonically isomorphic in @Set[P_{CombTerm}]@ to @RT(skPreimage)(Y)@.
-}
skLoweringTriposDirIso ::
    forall (eps :: CombTerm) (y :: Type) (okY :: y -> Type) (eqY :: TPred (RTPred CombTerm) (TriPair y y)).
    TriposGeomBridge CombTerm CombTerm CApp CombConv (CComb CK) (CComb CS) CApp SKEq (CComb CK) (CComb CS) SKEq eps ->
    TriObj (RTPred CombTerm) (PEntails CombTerm CApp SKEq) (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) SKEq) (PReidxGraph CombTerm SKEq) y okY eqY ->
    TriIso
        (RTPred CombTerm)
        (PEntails CombTerm CApp CombConv)
        (PMeetGraph CombTerm CApp (CComb CK) (CComb CS) CombConv)
        (PReidxGraph CombTerm CombConv)
        (PExistsGraph CombTerm CombConv)
        y
        (AllOk y)
        (RTToTriEq CombTerm y (MapRTRel CombTerm CombTerm CombConv y y (TriToRTEq CombTerm SKEq y okY eqY) SKEq))
        (RTSing CombTerm y)
        (AllOk (RTSing CombTerm y))
        (RTToTriEq CombTerm (RTSing CombTerm y) (DirectRel CombTerm CombTerm CApp SKEq eps (RTSing CombTerm y) (RTSing CombTerm y) (RTExpEq CombTerm CApp SKEq (CComb CK) (CComb CS) RTUnit y (RTTermEq CombTerm) (TriToRTEq CombTerm SKEq y okY eqY))))
        (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY))
        (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY))
        (PReidxPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair y (RTSing CombTerm y)) (Proj12Rel y (RTSing CombTerm y) y) (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY)))
        (PReidxPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair (RTSing CombTerm y) y) (Proj23Rel y (RTSing CombTerm y) y) (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY)))
        (PMeetPred CombTerm CApp (CComb CK) (CComb CS) CombConv (TriTriple y (RTSing CombTerm y) y) (PReidxPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair y (RTSing CombTerm y)) (Proj12Rel y (RTSing CombTerm y) y) (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY))) (PReidxPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair (RTSing CombTerm y) y) (Proj23Rel y (RTSing CombTerm y) y) (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY))))
        (PExistsPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair y y) (TripleOk y (RTSing CombTerm y) y (AllOk y) (AllOk (RTSing CombTerm y)) (AllOk y)) (Proj13Rel y (RTSing CombTerm y) y) (PMeetPred CombTerm CApp (CComb CK) (CComb CS) CombConv (TriTriple y (RTSing CombTerm y) y) (PReidxPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair y (RTSing CombTerm y)) (Proj12Rel y (RTSing CombTerm y) y) (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY))) (PReidxPred CombTerm CombConv (TriTriple y (RTSing CombTerm y) y) (TriPair (RTSing CombTerm y) y) (Proj23Rel y (RTSing CombTerm y) y) (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY)))))
        (PReidxPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair (RTSing CombTerm y) y) (Proj12Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY)))
        (PReidxPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair y (RTSing CombTerm y)) (Proj23Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY)))
        (PMeetPred CombTerm CApp (CComb CK) (CComb CS) CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (PReidxPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair (RTSing CombTerm y) y) (Proj12Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY))) (PReidxPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair y (RTSing CombTerm y)) (Proj23Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY))))
        (PExistsPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair (RTSing CombTerm y) (RTSing CombTerm y)) (TripleOk (RTSing CombTerm y) y (RTSing CombTerm y) (AllOk (RTSing CombTerm y)) (AllOk y) (AllOk (RTSing CombTerm y))) (Proj13Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (PMeetPred CombTerm CApp (CComb CK) (CComb CS) CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (PReidxPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair (RTSing CombTerm y) y) (Proj12Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (RTToTriRel CombTerm (RTSing CombTerm y) y (SKLoweringDirBwd eps y okY eqY))) (PReidxPred CombTerm CombConv (TriTriple (RTSing CombTerm y) y (RTSing CombTerm y)) (TriPair y (RTSing CombTerm y)) (Proj23Rel (RTSing CombTerm y) y (RTSing CombTerm y)) (RTToTriRel CombTerm y (RTSing CombTerm y) (SKLoweringDirFwd eps y okY eqY)))))
skLoweringTriposDirIso bridge objY =
    rtIsoToTriIso
        (CComb CK)
        (CComb CS)
        combTermIsCombinatoryAlgebra
        (skLoweringDirIso (tgbRTGeom bridge) (triObjToRTSet (CComb CK) (CComb CS) skIsCombinatoryAlgebra objY))

-- ---------------------------------------------------------------------------
-- 6. Concrete instances for CombTerm, {S, K}, and Barker's Iota
-- ---------------------------------------------------------------------------

-- | Regular LCCC package for @Asm(CombTerm)@.
combTermAsmRegularLCCC :: AsmRegularLCCC CombTerm CApp (CComb CK) (CComb CS) CombConv
combTermAsmRegularLCCC = asmRegularLCCC (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Subobject hyperdoctrine of @Asm(CombTerm)@.
combTermAsmRegSubHyperdoctrine :: AsmRegSubHyperdoctrine CombTerm CApp (CComb CK) (CComb CS) CombConv
combTermAsmRegSubHyperdoctrine = asmRegSubHyperdoctrine (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Codiscrete sub-assembly tripos @Sub_(Asm(CombTerm)) . nabla@.
combTermAsmCodiscSubTripos ::
    Tripos
        (RTPred CombTerm)
        (SubOkEnt CombTerm CApp CombConv)
        (SubOkMeetGraph CombTerm CApp CombConv (CComb CK) (CComb CS))
        (SubOkImpGraph CombTerm CApp CombConv)
        (SubOkReidxGraph CombTerm CombConv)
        (SubOkExistsGraph CombTerm CApp CombConv (CComb CK) (CComb CS))
        (SubOkForallGraph CombTerm CApp CombConv)
        (PTrPred CombTerm)
combTermAsmCodiscSubTripos = asmCodiscSubTripos (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Tripos equivalence @Sub_(Asm(CombTerm)) . nabla ~= P_{CombTerm}@.
combTermAsmSubTriposEquivPA :: TriposEquivAsmPA CombTerm CApp (CComb CK) (CComb CS) CombConv
combTermAsmSubTriposEquivPA = asmSubTriposEquivPA (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Elementary topos @Set[Sub_(Asm(CombTerm)) . nabla]@.
combTermAsmSubTriposTopos ::
    TriposTopos
        (RTPred CombTerm)
        (SubOkEnt CombTerm CApp CombConv)
        (SubOkMeetGraph CombTerm CApp CombConv (CComb CK) (CComb CS))
        (SubOkImpGraph CombTerm CApp CombConv)
        (SubOkReidxGraph CombTerm CombConv)
        (SubOkExistsGraph CombTerm CApp CombConv (CComb CK) (CComb CS))
        (SubOkForallGraph CombTerm CApp CombConv)
        (PTrPred CombTerm)
        (RTCurryRel CombTerm)
combTermAsmSubTriposTopos = asmSubTriposTopos (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Locally cartesian closed category @Set[Sub_(Asm(CombTerm)) . nabla]@.
combTermAsmSubTriposLCCC ::
    TriposLCCC
        (RTPred CombTerm)
        (SubOkEnt CombTerm CApp CombConv)
        (SubOkMeetGraph CombTerm CApp CombConv (CComb CK) (CComb CS))
        (SubOkImpGraph CombTerm CApp CombConv)
        (SubOkReidxGraph CombTerm CombConv)
        (SubOkExistsGraph CombTerm CApp CombConv (CComb CK) (CComb CS))
        (SubOkForallGraph CombTerm CApp CombConv)
        (PTrPred CombTerm)
        (RTCurryRel CombTerm)
combTermAsmSubTriposLCCC = asmSubTriposLCCC (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra

-- | Regular LCCC package for @Asm({S, K})@.
skAsmRegularLCCC :: AsmRegularLCCC CombTerm CApp (CComb CK) (CComb CS) SKEq
skAsmRegularLCCC = asmRegularLCCC (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Subobject hyperdoctrine of @Asm({S, K})@.
skAsmRegSubHyperdoctrine :: AsmRegSubHyperdoctrine CombTerm CApp (CComb CK) (CComb CS) SKEq
skAsmRegSubHyperdoctrine = asmRegSubHyperdoctrine (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Codiscrete sub-assembly tripos @Sub_(Asm({S, K})) . nabla@.
skAsmCodiscSubTripos ::
    Tripos
        (RTPred CombTerm)
        (SubOkEnt CombTerm CApp SKEq)
        (SubOkMeetGraph CombTerm CApp SKEq (CComb CK) (CComb CS))
        (SubOkImpGraph CombTerm CApp SKEq)
        (SubOkReidxGraph CombTerm SKEq)
        (SubOkExistsGraph CombTerm CApp SKEq (CComb CK) (CComb CS))
        (SubOkForallGraph CombTerm CApp SKEq)
        (PTrPred CombTerm)
skAsmCodiscSubTripos = asmCodiscSubTripos (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Tripos equivalence @Sub_(Asm({S, K})) . nabla ~= P_{SK}@.
skAsmSubTriposEquivPA :: TriposEquivAsmPA CombTerm CApp (CComb CK) (CComb CS) SKEq
skAsmSubTriposEquivPA = asmSubTriposEquivPA (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Elementary topos @Set[Sub_(Asm({S, K})) . nabla]@.
skAsmSubTriposTopos ::
    TriposTopos
        (RTPred CombTerm)
        (SubOkEnt CombTerm CApp SKEq)
        (SubOkMeetGraph CombTerm CApp SKEq (CComb CK) (CComb CS))
        (SubOkImpGraph CombTerm CApp SKEq)
        (SubOkReidxGraph CombTerm SKEq)
        (SubOkExistsGraph CombTerm CApp SKEq (CComb CK) (CComb CS))
        (SubOkForallGraph CombTerm CApp SKEq)
        (PTrPred CombTerm)
        (RTCurryRel CombTerm)
skAsmSubTriposTopos = asmSubTriposTopos (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Locally cartesian closed category @Set[Sub_(Asm({S, K})) . nabla]@.
skAsmSubTriposLCCC ::
    TriposLCCC
        (RTPred CombTerm)
        (SubOkEnt CombTerm CApp SKEq)
        (SubOkMeetGraph CombTerm CApp SKEq (CComb CK) (CComb CS))
        (SubOkImpGraph CombTerm CApp SKEq)
        (SubOkReidxGraph CombTerm SKEq)
        (SubOkExistsGraph CombTerm CApp SKEq (CComb CK) (CComb CS))
        (SubOkForallGraph CombTerm CApp SKEq)
        (PTrPred CombTerm)
        (RTCurryRel CombTerm)
skAsmSubTriposLCCC = asmSubTriposLCCC (CComb CK) (CComb CS) skIsCombinatoryAlgebra

-- | Regular LCCC package for @Asm(Iota)@.
iotaAsmRegularLCCC :: AsmRegularLCCC IotaTerm IApp (iotaOp CK) (iotaOp CS) (Conv IotaStep)
iotaAsmRegularLCCC = asmRegularLCCC (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | Subobject hyperdoctrine of @Asm(Iota)@.
iotaAsmRegSubHyperdoctrine :: AsmRegSubHyperdoctrine IotaTerm IApp (iotaOp CK) (iotaOp CS) (Conv IotaStep)
iotaAsmRegSubHyperdoctrine = asmRegSubHyperdoctrine (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | Codiscrete sub-assembly tripos @Sub_(Asm(Iota)) . nabla@.
iotaAsmCodiscSubTripos ::
    Tripos
        (RTPred IotaTerm)
        (SubOkEnt IotaTerm IApp (Conv IotaStep))
        (SubOkMeetGraph IotaTerm IApp (Conv IotaStep) (iotaOp CK) (iotaOp CS))
        (SubOkImpGraph IotaTerm IApp (Conv IotaStep))
        (SubOkReidxGraph IotaTerm (Conv IotaStep))
        (SubOkExistsGraph IotaTerm IApp (Conv IotaStep) (iotaOp CK) (iotaOp CS))
        (SubOkForallGraph IotaTerm IApp (Conv IotaStep))
        (PTrPred IotaTerm)
iotaAsmCodiscSubTripos = asmCodiscSubTripos (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | Tripos equivalence @Sub_(Asm(Iota)) . nabla ~= P_{Iota}@.
iotaAsmSubTriposEquivPA :: TriposEquivAsmPA IotaTerm IApp (iotaOp CK) (iotaOp CS) (Conv IotaStep)
iotaAsmSubTriposEquivPA = asmSubTriposEquivPA (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | Elementary topos @Set[Sub_(Asm(Iota)) . nabla]@.
iotaAsmSubTriposTopos ::
    TriposTopos
        (RTPred IotaTerm)
        (SubOkEnt IotaTerm IApp (Conv IotaStep))
        (SubOkMeetGraph IotaTerm IApp (Conv IotaStep) (iotaOp CK) (iotaOp CS))
        (SubOkImpGraph IotaTerm IApp (Conv IotaStep))
        (SubOkReidxGraph IotaTerm (Conv IotaStep))
        (SubOkExistsGraph IotaTerm IApp (Conv IotaStep) (iotaOp CK) (iotaOp CS))
        (SubOkForallGraph IotaTerm IApp (Conv IotaStep))
        (PTrPred IotaTerm)
        (RTCurryRel IotaTerm)
iotaAsmSubTriposTopos = asmSubTriposTopos (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

-- | Locally cartesian closed category @Set[Sub_(Asm(Iota)) . nabla]@.
iotaAsmSubTriposLCCC ::
    TriposLCCC
        (RTPred IotaTerm)
        (SubOkEnt IotaTerm IApp (Conv IotaStep))
        (SubOkMeetGraph IotaTerm IApp (Conv IotaStep) (iotaOp CK) (iotaOp CS))
        (SubOkImpGraph IotaTerm IApp (Conv IotaStep))
        (SubOkReidxGraph IotaTerm (Conv IotaStep))
        (SubOkExistsGraph IotaTerm IApp (Conv IotaStep) (iotaOp CK) (iotaOp CS))
        (SubOkForallGraph IotaTerm IApp (Conv IotaStep))
        (PTrPred IotaTerm)
        (RTCurryRel IotaTerm)
iotaAsmSubTriposLCCC = asmSubTriposLCCC (iotaOp CK) (iotaOp CS) iotaIsCombinatoryAlgebra

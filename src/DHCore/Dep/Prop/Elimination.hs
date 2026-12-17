{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | UNFINISHED. This module checks part of the @-XPropTypes@ proposal.
GHC does not implement the proposed flag.

The proofs cover elimination from proof hypotheses in a finite fragment
of adjoint HOL.
The types of computational terms expose no elimination rule for disjunction
or squash. The model admits empty elimination and equality transport at
semantic Boolean indices.

The source interpreter keeps proof witnesses. The runtime interpreter
receives only their erasure. The agreement theorem ranges over typed proof
environments with inhabitants for every hypothesis. It concerns a finite
object calculus and does not interpret FC coercions or partial Haskell terms.

TODO

Extend the erasure proof to proof-indexed conversion. Keep nominal
equality separate from logical equivalence. Prove that @evalPure@ on the
extracted syntax agrees with runtime evaluation under related environments.
-}
module DHCore.Dep.Prop.Elimination (
    SquashedBool,
    ProofIndex (..),
    ProofTerm (..),
    ProofValue (..),
    ProofEnv (..),
    evalProof (..),
    ValueType (..),
    ValueTerm (..),
    SourceEval,
    SourceResult (..),
    evalSource,
    RuntimeTerm (..),
    Erases,
    Erased (..),
    erase,
    RuntimeEval,
    RuntimeResult (..),
    evalRuntime,
    runtimeDeterministic,
    erasureSound,
    observeRuntimeExtraction,
    proofHypothesesIrrelevant,
    noProofDiscriminator,
    orTopEquivalent,
    orTopSemanticallyEqual,
    orTopNominallyDistinct,
) where

import DHCore.Dep.NonComputable.BoxErasure (BoxRewrite (..), extractBoxRewrite)
import Data.Kind (Type)
import Data.List (List)
import Data.Logic.Adjoint.HOL.Dependent (
    HOLBoolPred (..),
    HOLCForm (..),
    HOLCalc (..),
    HOLMode (..),
    HOLSemBool (..),
    HOLSemProp (..),
    HOLTy (..),
    HOLVBoolExpr (..),
    evalHOLCForm (..),
    evalHOLVBool (..),
    holSemBoolEq (..),
    holSoundness,
    holVNonDegenerate,
 )
import Data.Logic.Adjoint.NonComputable.Dependent (
    Elem (..),
    FullMode (..),
    NCTerm (..),
    NCTy (..),
    PureLogTerm (..),
    TotalValMode (..),
    extractLogical (..),
 )
import Data.Tuple (Tuple2)
import Data.Type.Equality ((:~:) (..))
import Data.Type.Equality.Dependent (Inspect (Reveal))
import Data.Void (Void)

-- | In this finite model, squashing a Bool is existential truth over Bool.
type SquashedBool = HCExistsBool HBPTrue

-- | Scope evidence for a proof hypothesis.
type ProofIndex :: List HOLCForm -> HOLCForm -> Type
data ProofIndex gamma p where
    Here :: ProofIndex (p : gamma) p
    There :: ProofIndex gamma p -> ProofIndex (q : gamma) p

-- | Source proof syntax. In both case rules the common motive is a formula.
type ProofTerm :: List HOLCForm -> HOLCForm -> Type
data ProofTerm gamma p where
    Hyp :: ProofIndex gamma p -> ProofTerm gamma p
    TopIntro :: ProofTerm gamma HCTop
    OrLeft :: ProofTerm gamma p -> ProofTerm gamma (HCOr p q)
    OrRight :: ProofTerm gamma q -> ProofTerm gamma (HCOr p q)
    OrCase ::
        ProofTerm gamma (HCOr p q) ->
        ProofTerm (p : gamma) r ->
        ProofTerm (q : gamma) r ->
        ProofTerm gamma r
    Squash :: HOLSemBool -> ProofTerm gamma SquashedBool
    SquashCase ::
        ProofTerm gamma SquashedBool ->
        ProofTerm gamma p ->
        ProofTerm gamma p ->
        ProofTerm gamma p
    FromHOLEquality ::
        foreach (a :: HOLVBoolExpr) (b :: HOLVBoolExpr) ->
        HOLCalc HOLC (HTProp (HCEqBool a b)) ->
        ProofTerm gamma (HCEqBool a b)

-- | Source proof values retain the disjunct and the squashed witness.
type ProofValue :: HOLCForm -> Type
data ProofValue p where
    TopValue :: ProofValue HCTop
    LeftValue :: ProofValue p -> ProofValue (HCOr p q)
    RightValue :: ProofValue q -> ProofValue (HCOr p q)
    SquashValue :: HOLSemBool -> ProofValue SquashedBool
    EqValue :: evalHOLVBool a :~: evalHOLVBool b -> ProofValue (HCEqBool a b)

-- | A source value for each open proof hypothesis.
type ProofEnv :: List HOLCForm -> Type
data ProofEnv gamma where
    NoProofs :: ProofEnv []
    AddProof :: ProofValue p -> ProofEnv gamma -> ProofEnv (p : gamma)

-- | Read a proof hypothesis.
lookupProof :: ProofEnv gamma -> ProofIndex gamma p -> ProofValue p
lookupProof NoProofs i = case i of {}
lookupProof (AddProof proof _) Here = proof
lookupProof (AddProof _ env) (There i) = lookupProof env i

-- | Reflect truth of the adjoint model's Bool equality to semantic equality.
reflectBoolEq ::
    foreach (a :: HOLSemBool) (b :: HOLSemBool) ->
    holSemBoolEq a b :~: PropTrue ->
    a :~: b
reflectBoolEq SemFalse SemFalse Refl = Refl
reflectBoolEq SemFalse SemTrue proof = case proof of {}
reflectBoolEq SemTrue SemFalse proof = case proof of {}
reflectBoolEq SemTrue SemTrue Refl = Refl

-- | Interpret a proof without discarding its branch or witness.
evalProof :: ProofEnv gamma -> ProofTerm gamma p -> ProofValue p
evalProof env (Hyp i) = lookupProof env i
evalProof _ TopIntro = TopValue
evalProof env (OrLeft proof) = LeftValue (evalProof env proof)
evalProof env (OrRight proof) = RightValue (evalProof env proof)
evalProof env (OrCase choice left right) = case evalProof env choice of
    LeftValue proof -> evalProof (AddProof proof env) left
    RightValue proof -> evalProof (AddProof proof env) right
evalProof _ (Squash value) = SquashValue value
evalProof env (SquashCase squashed onFalse onTrue) = case evalProof env squashed of
    SquashValue SemFalse -> evalProof env onFalse
    SquashValue SemTrue -> evalProof env onTrue
evalProof _ (FromHOLEquality a b proof) =
    EqValue (reflectBoolEq (evalHOLVBool a) (evalHOLVBool b) (holSoundness proof))

-- | Value types in the fragment, with an indexed copy of the Boolean carrier.
data ValueType = VBool | VIndexed HOLSemBool

-- | Terms with open proof hypotheses and one retained Boolean input.
type ValueTerm :: List HOLCForm -> ValueType -> Type
data ValueTerm gamma a where
    Input :: ValueTerm gamma VBool
    Literal :: HOLSemBool -> ValueTerm gamma VBool
    If :: ValueTerm gamma VBool -> ValueTerm gamma a -> ValueTerm gamma a -> ValueTerm gamma a
    WithProof :: ProofTerm gamma p -> ValueTerm (p : gamma) a -> ValueTerm gamma a
    Tag :: foreach (b :: HOLSemBool) -> ValueTerm gamma (VIndexed b)
    Untag :: ValueTerm gamma (VIndexed b) -> ValueTerm gamma VBool
    Absurd :: ProofTerm gamma HCBot -> ValueTerm gamma a
    Transport ::
        ProofTerm gamma (HCEqBool a b) ->
        ValueTerm gamma (VIndexed (evalHOLVBool a)) ->
        ValueTerm gamma (VIndexed (evalHOLVBool b))

-- | Evaluation of a value term under its actual proof environment.
type SourceEval ::
    forall {gamma :: List HOLCForm} {a :: ValueType}.
    ProofEnv gamma -> HOLSemBool -> ValueTerm gamma a -> HOLSemBool -> Type
data SourceEval env input term result where
    SInput :: SourceEval env input Input input
    SLiteral :: SourceEval env input (Literal b) b
    SIfTrue ::
        SourceEval env input cond SemTrue ->
        SourceEval env input yes result ->
        SourceEval env input (If cond yes no) result
    SIfFalse ::
        SourceEval env input cond SemFalse ->
        SourceEval env input no result ->
        SourceEval env input (If cond yes no) result
    SWithProof ::
        SourceEval (AddProof (evalProof env proof) env) input body result ->
        SourceEval env input (WithProof proof body) result
    STag :: SourceEval env input (Tag b) b
    SUntag :: SourceEval env input body result -> SourceEval env input (Untag body) result
    STransport ::
        forall
            {gamma}
            {a :: HOLVBoolExpr}
            {b :: HOLVBoolExpr}
            {env :: ProofEnv gamma}
            {input :: HOLSemBool}
            {result :: HOLSemBool}
            {proof :: ProofTerm gamma (HCEqBool a b)}
            {body :: ValueTerm gamma (VIndexed (evalHOLVBool a))}.
        evalHOLVBool a :~: evalHOLVBool b ->
        SourceEval env input body result ->
        SourceEval env input (Transport proof body) result

-- | An observed Boolean and the source derivation that produces it.
type SourceResult ::
    forall {gamma :: List HOLCForm} {a :: ValueType}.
    ProofEnv gamma -> HOLSemBool -> ValueTerm gamma a -> Type
data SourceResult env input term where
    SourceResult ::
        foreach (result :: HOLSemBool) ->
        SourceEval env input term result ->
        SourceResult env input term

-- | Evaluate each source term in an inhabited environment.
evalSource ::
    foreach (env :: ProofEnv gamma) (input :: HOLSemBool) (term :: ValueTerm gamma a) ->
    SourceResult env input term
evalSource _ input Input = SourceResult input SInput
evalSource _ _ (Literal b) = SourceResult b SLiteral
evalSource env input (If cond yes no) = case evalSource env input cond of
    SourceResult SemTrue test -> case evalSource env input yes of
        SourceResult b chosen -> SourceResult b (SIfTrue test chosen)
    SourceResult SemFalse test -> case evalSource env input no of
        SourceResult b chosen -> SourceResult b (SIfFalse test chosen)
evalSource env input (WithProof proof body) =
    case evalSource (AddProof (evalProof env proof) env) input body of
        SourceResult b chosen -> SourceResult b (SWithProof chosen)
evalSource _ _ (Tag b) = SourceResult b STag
evalSource env input (Untag body) = case evalSource env input body of
    SourceResult b chosen -> SourceResult b (SUntag chosen)
evalSource env _ (Absurd proof) = case evalProof env proof of {}
evalSource env input (Transport proof body) = case evalProof env proof of
    EqValue Refl -> case evalSource env input body of
        SourceResult b chosen -> SourceResult b (STransport Refl chosen)

-- | Runtime terms have no representation for proofs or Boolean type indices.
data RuntimeTerm
    = RInput
    | RLiteral HOLSemBool
    | RIf RuntimeTerm RuntimeTerm RuntimeTerm
    | RUnreachable

-- | Evidence that erasure deletes the proof terms from this source term.
type Erases :: forall {gamma :: List HOLCForm} {a :: ValueType}. ValueTerm gamma a -> RuntimeTerm -> Type
data Erases term runtime where
    EInput :: Erases Input RInput
    ELiteral :: Erases (Literal b) (RLiteral b)
    EIf :: Erases cond c -> Erases yes y -> Erases no n -> Erases (If cond yes no) (RIf c y n)
    EWithProof :: Erases body x -> Erases (WithProof proof body) x
    ETag :: Erases (Tag b) (RLiteral b)
    EUntag :: Erases body x -> Erases (Untag body) x
    EAbsurd :: Erases (Absurd proof) RUnreachable
    ETransport :: Erases body x -> Erases (Transport proof body) x

-- | Erased runtime syntax and its relation to the source term.
type Erased :: forall {gamma :: List HOLCForm} {a :: ValueType}. ValueTerm gamma a -> Type
data Erased term where
    Erased :: foreach (runtime :: RuntimeTerm) -> Erases term runtime -> Erased term

-- | Delete proof terms and equality casts. Keep an empty case as unreachable.
erase :: foreach (term :: ValueTerm gamma a) -> Erased term
erase Input = Erased RInput EInput
erase (Literal b) = Erased (RLiteral b) ELiteral
erase (If cond yes no) = case erase cond of
    Erased c ec -> case erase yes of
        Erased y ey -> case erase no of
            Erased n en -> Erased (RIf c y n) (EIf ec ey en)
erase (WithProof _ body) = case erase body of
    Erased x ex -> Erased x (EWithProof ex)
erase (Tag b) = Erased (RLiteral b) ETag
erase (Untag body) = case erase body of
    Erased x ex -> Erased x (EUntag ex)
erase (Absurd _) = Erased RUnreachable EAbsurd
erase (Transport _ body) = case erase body of
    Erased x ex -> Erased x (ETransport ex)

-- | Evaluation of runtime syntax without any proof context.
type RuntimeEval :: HOLSemBool -> RuntimeTerm -> Maybe HOLSemBool -> Type
data RuntimeEval input term result where
    RRead :: RuntimeEval input RInput (Just input)
    RConstant :: RuntimeEval input (RLiteral b) (Just b)
    RTakeTrue :: RuntimeEval input cond (Just SemTrue) -> RuntimeEval input yes b -> RuntimeEval input (RIf cond yes no) b
    RTakeFalse :: RuntimeEval input cond (Just SemFalse) -> RuntimeEval input no b -> RuntimeEval input (RIf cond yes no) b
    RStop :: RuntimeEval input cond Nothing -> RuntimeEval input (RIf cond yes no) Nothing
    REmpty :: RuntimeEval input RUnreachable Nothing

-- | A runtime result and its derivation. Nothing marks an unreachable case.
type RuntimeResult :: HOLSemBool -> RuntimeTerm -> Type
data RuntimeResult input term where
    RuntimeResult ::
        foreach (result :: Maybe HOLSemBool) ->
        RuntimeEval input term result ->
        RuntimeResult input term

-- | Evaluate runtime syntax independently of the source evaluator.
evalRuntime ::
    foreach (input :: HOLSemBool) (term :: RuntimeTerm) ->
    RuntimeResult input term
evalRuntime input RInput = RuntimeResult (Just input) RRead
evalRuntime _ (RLiteral b) = RuntimeResult (Just b) RConstant
evalRuntime input (RIf cond yes no) = case evalRuntime input cond of
    RuntimeResult (Just SemTrue) test -> case evalRuntime input yes of
        RuntimeResult b chosen -> RuntimeResult b (RTakeTrue test chosen)
    RuntimeResult (Just SemFalse) test -> case evalRuntime input no of
        RuntimeResult b chosen -> RuntimeResult b (RTakeFalse test chosen)
    RuntimeResult Nothing test -> RuntimeResult Nothing (RStop test)
evalRuntime _ RUnreachable = RuntimeResult Nothing REmpty

-- | Every runtime derivation for the same term and input has the same result.
runtimeDeterministic :: RuntimeEval input term a -> RuntimeEval input term b -> a :~: b
runtimeDeterministic RRead RRead = Refl
runtimeDeterministic RConstant RConstant = Refl
runtimeDeterministic (RTakeTrue _ a) (RTakeTrue _ b) = runtimeDeterministic a b
runtimeDeterministic (RTakeTrue a _) (RTakeFalse b _) = case runtimeDeterministic a b of {}
runtimeDeterministic (RTakeTrue a _) (RStop b) = case runtimeDeterministic a b of {}
runtimeDeterministic (RTakeFalse a _) (RTakeTrue b _) = case runtimeDeterministic a b of {}
runtimeDeterministic (RTakeFalse _ a) (RTakeFalse _ b) = runtimeDeterministic a b
runtimeDeterministic (RTakeFalse a _) (RStop b) = case runtimeDeterministic a b of {}
runtimeDeterministic (RStop a) (RTakeTrue b _) = case runtimeDeterministic a b of {}
runtimeDeterministic (RStop a) (RTakeFalse b _) = case runtimeDeterministic a b of {}
runtimeDeterministic (RStop _) (RStop _) = Refl
runtimeDeterministic REmpty REmpty = Refl

-- | Translate any successful source observation to a matching runtime derivation.
erasureSound ::
    Erases term runtime ->
    SourceEval env input term result ->
    RuntimeEval input runtime (Just result)
erasureSound EInput SInput = RRead
erasureSound ELiteral SLiteral = RConstant
erasureSound (EIf c y _) (SIfTrue dc dy) = RTakeTrue (erasureSound c dc) (erasureSound y dy)
erasureSound (EIf c _ n) (SIfFalse dc dn) = RTakeFalse (erasureSound c dc) (erasureSound n dn)
erasureSound (EWithProof e) (SWithProof d) = erasureSound e d
erasureSound ETag STag = RConstant
erasureSound (EUntag e) (SUntag d) = erasureSound e d
erasureSound EAbsurd d = case d of {}
erasureSound (ETransport e) (STransport _ d) = erasureSound e d

-- | The logical embedding returns either an unreachable marker or a Bool.
type LogicalObservation = TYSum TYUnit TYBool

-- | Translate the runtime syntax directly to pure logical syntax.
pureEmbed :: foreach (i :: Elem ctx TYBool) (runtime :: RuntimeTerm) -> PureLogTerm ctx LogicalObservation
pureEmbed i RInput = PLInR (PLVar i)
pureEmbed _ (RLiteral SemFalse) = PLInR PLFalse
pureEmbed _ (RLiteral SemTrue) = PLInR PLTrue
pureEmbed _ RUnreachable = PLInL PLUnit
pureEmbed (i :: Elem ctx TYBool) (RIf cond yes no) =
    PLCaseSum
        (pureEmbed i cond)
        (PLInL PLUnit)
        ( PLSnd
            ( PLPair
                (PLBoxErase :: PureLogTerm (TYBool : ctx) (TYSquash TYBool))
                (PLIf (PLVar ElemHere) (pureEmbed (ElemThere i) yes) (pureEmbed (ElemThere i) no))
            )
        )

-- | The original and revised logical terms and their common pure syntax.
type RuntimeExtraction :: forall {ctx :: List NCTy}. Elem ctx TYBool -> RuntimeTerm -> Type
data RuntimeExtraction (i :: Elem ctx TYBool) runtime where
    RuntimeExtraction ::
        foreach (original :: NCTerm ctx MLogical LogicalObservation) (revised :: NCTerm ctx MLogical LogicalObservation) ->
        BoxRewrite original revised ->
        extractLogical original :~: pureEmbed i runtime ->
        RuntimeExtraction i runtime

-- | Put an actual non-computable choice inside a proposition box.
type BoxOf (b :: NCTerm ctx MLogical TYBool) =
    NCBoxPropL (NCSquash TVNonComputable (NCChoice (NCPropToNC (NCSquash TVLogical b))))

-- | Construct the box and retain its exact term index.
boxOf :: foreach (b :: NCTerm ctx MLogical TYBool) -> Inspect (BoxOf b)
boxOf b = Reveal (NCBoxPropL (NCSquash TVNonComputable (NCChoice (NCPropToNC (NCSquash TVLogical b))))) Refl

-- | Embed each runtime branch and prove its extracted syntax by induction.
extractRuntime :: foreach (i :: Elem ctx TYBool) (runtime :: RuntimeTerm) -> RuntimeExtraction i runtime
extractRuntime i RInput = RuntimeExtraction (NCInR (NCVar i)) (NCInR (NCVar i)) KeepTerm Refl
extractRuntime _ (RLiteral SemFalse) = RuntimeExtraction (NCInR NCFalse) (NCInR NCFalse) KeepTerm Refl
extractRuntime _ (RLiteral SemTrue) = RuntimeExtraction (NCInR NCTrue) (NCInR NCTrue) KeepTerm Refl
extractRuntime _ RUnreachable = RuntimeExtraction (NCInL NCUnit) (NCInL NCUnit) KeepTerm Refl
extractRuntime (i :: Elem ctx TYBool) (RIf cond yes no) =
    case extractRuntime i cond of
        RuntimeExtraction c c' dc Refl -> case extractRuntime (ElemThere i :: Elem (TYBool : ctx) TYBool) yes of
            RuntimeExtraction y y' dy Refl -> case extractRuntime (ElemThere i :: Elem (TYBool : ctx) TYBool) no of
                RuntimeExtraction n n' dn Refl -> case boxOf (NCVar ElemHere :: NCTerm (TYBool : ctx) MLogical TYBool) of
                    Reveal box Refl -> case boxOf (NCIf (NCVar ElemHere) NCFalse NCTrue :: NCTerm (TYBool : ctx) MLogical TYBool) of
                        Reveal box' Refl ->
                            RuntimeExtraction
                                (NCCaseSum c (NCInL NCUnit) (NCSnd (NCPair box (NCIf (NCVar ElemHere) y n))))
                                (NCCaseSum c' (NCInL NCUnit) (NCSnd (NCPair box' (NCIf (NCVar ElemHere) y' n'))))
                                (RewriteCaseSum dc KeepTerm (RewriteSnd (RewritePair RewriteBox (RewriteIf KeepTerm dy dn))))
                                Refl

{- Note [Runtime embedding and extraction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The right arm of each sum case binds the guard at ElemHere. ElemThere shifts
reads of the original input under that binder. The arm pairs a box with its
Boolean result and selects the second component. The two embeddings give the
box different choice payloads. Both payloads use the local guard.

pureEmbed describes the exact extracted syntax, including the unit box
marker. RuntimeResult is an observation of the same erased term. The theorem
relates its syntax to both logical terms. Agreement with the result of
evalPure is a separate open theorem. RUnreachable represents erasure of an
uninhabited source case. The theorem uses only its erased runtime observation.
-}

-- | Observe an erased term and prove the exact extraction of both embeddings.
observeRuntimeExtraction ::
    forall {ctx} {gamma} {a} {term :: ValueTerm gamma a} r.
    foreach (i :: Elem ctx TYBool) (input :: HOLSemBool) ->
    Erased term ->
    ( foreach
        (runtime :: RuntimeTerm)
        (original :: NCTerm ctx MLogical LogicalObservation)
        (revised :: NCTerm ctx MLogical LogicalObservation)
        (pureTerm :: PureLogTerm ctx LogicalObservation) ->
      Erases term runtime ->
      RuntimeResult input runtime ->
      BoxRewrite original revised ->
      extractLogical original :~: pureTerm ->
      extractLogical revised :~: pureTerm ->
      r
    ) ->
    r
observeRuntimeExtraction i input (Erased runtime erases) k =
    case extractRuntime i runtime of
        RuntimeExtraction original revised rewrite extracted -> case extractBoxRewrite rewrite of
            Refl -> k runtime original revised (pureEmbed i runtime) erases (evalRuntime input runtime) rewrite extracted extracted

-- | Changing proof inhabitants for the same hypotheses preserves observation.
proofHypothesesIrrelevant ::
    Erases term runtime ->
    SourceEval left input term a ->
    SourceEval right input term b ->
    a :~: b
proofHypothesesIrrelevant erased left right =
    case runtimeDeterministic (erasureSound erased left) (erasureSound erased right) of
        Refl -> Refl

-- | No value term distinguishes two proof environments by opposite Booleans.
noProofDiscriminator ::
    Erases term runtime ->
    SourceEval left input term SemTrue ->
    SourceEval right input term SemFalse ->
    Void
noProofDiscriminator erased left right =
    holVNonDegenerate (proofHypothesesIrrelevant erased left right)

-- | Implications in both directions between distinct proposition codes.
orTopEquivalent ::
    Tuple2
        (ProofValue (HCOr HCTop HCTop) -> ProofValue HCTop)
        (ProofValue HCTop -> ProofValue (HCOr HCTop HCTop))
orTopEquivalent = (eliminate, LeftValue)
  where
    eliminate :: ProofValue (HCOr HCTop HCTop) -> ProofValue HCTop
    eliminate (LeftValue witness) = witness
    eliminate (RightValue witness) = witness

-- | The two formulas have equal truth values in the adjoint model.
orTopSemanticallyEqual :: evalHOLCForm (HCOr HCTop HCTop) :~: evalHOLCForm HCTop
orTopSemanticallyEqual = Refl

-- | Logical equivalence does not imply equality of these nominal codes.
orTopNominallyDistinct :: HCOr HCTop HCTop :~: HCTop -> Void
orTopNominallyDistinct proof = case proof of {}

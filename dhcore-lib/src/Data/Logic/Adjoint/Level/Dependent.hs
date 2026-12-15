{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Predicative universe-level join-semilattice algebra ('LevelExpr', 'LevelLe'),
canonical ACUI normal forms ('LevelNF', 'normLevel'), decidable entailment and
equality ('decLevelLe', 'decLevelEq') with soundness, completeness, and
antisymmetry proofs, strict irreflexivity ('levelLeNotUpSelf', no @U u : U u@
cycles), universe-vs-mode separation via Proposition 9.26 ('levelGapNoCompat'),
a stratified Tarski universe / @ULift@ model ('StratCode', 'ElStrat',
'ULiftBox') enforcing the Hook-Howe strong-Sigma boundary
('hookHoweStrongSigmaLifted', 'noHookHoweSigmaInSameUniv'), and the
@ModeP -> ModeL@ boundary guard ('ModePCode', 'StratifiedAt',
'checkModePBoundary').

See Note [Canonical ACUI Normal Forms for Universe Levels] and
Note [Stratified Tarski Universe, Hook-Howe Sigma, and ModeP Boundary].
-}
module Data.Logic.Adjoint.Level.Dependent (
    -- * Peano natural order and arithmetic lemmas
    leRefl,
    leTrans,
    leAntisym,
    leSuccR,
    leZeroRight,
    notLeSuccSelf,
    ltIrrefl,
    ltTrans,
    ltToLe,
    leLtTrans,
    ltLeTrans,
    plusZeroR,
    plusSuccR,
    lePlusR,
    lePlusL,
    lePlusMono,
    leMaxL,
    leMaxR,
    leMaxLub,
    maxNatMono,
    maxNatIdem,
    maxNatComm,
    maxNatAssoc,
    maxNatZeroR,
    DecLE (..),
    decLE,
    NatCmp (..),
    cmpNat,

    -- * Algebraic universe-level expressions and valuation
    LevelExpr (..),
    LevelEnv (..),
    lookupLevelEnv (..),
    evalLevel (..),
    SemLevelLe,
    SemLevelEq,
    LevelLe (..),
    levelLeSound,
    levelLeNotUpSelf,
    semLevelLeNotUpSelf,
    levelGapNoCompat,

    -- * Canonical ACUI normal forms and decidable semilattice solver
    VarOff (..),
    LevelNF (..),
    nfConst (..),
    nfVars (..),
    evalVars (..),
    evalNF (..),
    nfUpVars (..),
    nfUp (..),
    mergeVars (..),
    nfMax (..),
    normLevel (..),
    AllGt (..),
    SortedVars (..),
    AllLeConst (..),
    CanonicalNF (..),
    normLevelCanonical,
    evalNormLevel,
    VarBoundIn (..),
    VarsLe (..),
    NFLe (..),
    nfLeRefl,
    nfLeTrans,
    nfLeSound,
    nfLeComplete,
    nfLeAntisym,
    nfMaxL,
    nfMaxR,
    nfMaxLub,
    nfUpMono,
    nfUpCancel,
    DecNFLe (..),
    decNFLe,
    DecLevelLe (..),
    decLevelLe,
    DecLevelEq (..),
    decLevelEq,
    levelLeCompleteNF,
    nfLeToLevelLe,
    normMaxIdem,
    normMaxComm,
    normMaxAssoc,
    normMaxZeroL,
    normMaxUpDist,
    normMaxAbsorbUp,

    -- * Stratified Tarski universe, ULift, and Hook-Howe strong Sigma boundary
    StratCode (..),
    ULiftBox (..),
    StratSum (..),
    StratPropVal (..),
    ElStrat,
    uliftIsoTo,
    uliftIsoFrom,
    uliftZeroLevelEq,
    hookHoweStrongSigmaLifted,
    noHookHoweSigmaInSameUniv,
    categoryCode,
    haskCatCode,
    haskCatLevelEq,
    propTriposCode,
    propTriposLevelEq,

    -- * ModeP to ModeL stratification boundary guard
    ModePCode (..),
    StratifiedAt (..),
    SomeStratified (..),
    promoteModeP,
    checkModePBoundary,
    noDynCrossing,
    noPolyBoxCrossing,
    noHurkensCrossing,
) where

import Data.Kind (Type)
import Data.Logic.Adjoint.Dual.Dependent (
    Compat,
    DualModeTheory,
    prop926NoStrictGap,
 )
import Data.Logic.Adjoint.Mode.Dependent (StructRule)
import Data.Nat.Dependent (
    LE (..),
    LTNat,
    Nat (..),
    maxNat (..),
    plus (..),
 )
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Equality.Dependent (Inspect (..), Matchability (..), inspect)
import Data.Void (Void)
import Prelude (Bool (..), Eq, Maybe (..), Ordering (..), Show)

{- Note [Canonical ACUI Normal Forms for Universe Levels]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An algebraic universe-level expression 'LevelExpr' built from @L0@, @LUp@,
@LMax@, and level variables @LVar v@ denotes a natural number under every
assignment @env :: Nat -> Nat@ (Harper and Pollack 1991; Sozeau and Tabareau,
ITP 2014; Carneiro 2019).

Every expression normalizes via 'normLevel' to a canonical 'LevelNF'
@MkLevelNF c0 [(v_1, c_1), ..., (v_k, c_k)]@ satisfying two invariants
('CanonicalNF'):

  1. Strict variable ordering ('SortedVars'): @v_1 < v_2 < ... < v_k@.
  2. Constant-floor saturation ('AllLeConst'): @c_i <= c0@ for every @(v_i, c_i)@.

Because @env v_i >= 0@ implies @env v_i + c_i >= c_i@, saturating @c0@ to
@max(c0, c_1, ..., c_k)@ preserves semantics for every valuation ('evalNormLevel')
while making @evalNF (\_ -> Zero) (MkLevelNF c0 vs) == c0@. Under this
invariant, universal semilattice entailment @forall env. eval env u <= eval env v@
holds if and only if 'NFLe' holds ('nfLeSound' and 'nfLeComplete'): @c1 <= c2@
and every @(v, c)@ in @u@ is dominated by @(v, d)@ in @v@ with @c <= d@.

Mutual entailment on canonical normal forms implies propositional equality
('nfLeAntisym'), yielding all six ACUI semilattice identities directly
('normMaxIdem', 'normMaxComm', 'normMaxAssoc', 'normMaxZeroL',
'normMaxUpDist', 'normMaxAbsorbUp').

Universe levels cannot be encoded as strict order gaps inside a dual mode
theory (Aram Hăvărneanu, Adjoint Logic, manuscript, December 2026,
Proposition 9.26; witnessed via 'levelGapNoCompat'); 'LevelExpr' is therefore
an orthogonal algebraic index sort.
-}

{- Note [Stratified Tarski Universe, Hook-Howe Sigma, and ModeP Boundary]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Predicative stratification (Martin-Löf 1984; Girard 1972; Coquand 1986;
Hurkens 1995; Carneiro 2019) avoids @Type :: Type@ paradoxes by indexing
universes by 'LevelExpr':

  * @U u@ inhabits @U (LUp u)@ ('SCUniv'); self-typing requires @LUp u <= u@,
    which is uninhabited ('levelLeNotUpSelf').
  * Dependent products and strong dependent pairs inhabit @U (LMax u v)@
    ('SCPi', 'SCSigma').
  * Strong @Sigma@ over @U u@ inhabits @U (LMax (LUp u) v)@ — at least
    @LUp u@ ('hookHoweStrongSigmaLifted') and never @U u@
    ('noHookHoweSigmaInSameUniv'), blocking the impredicative strong
    existential collapse of Hook and Howe (1986).
  * Impredicative @Prop@ inhabits @U L0@ ('SCProp') and lifts explicitly to
    @U (LMax L0 u)@ via zero-cost 'SCULift' / 'ULiftBox'.
  * Unstratified @ModeP@ datatypes ('MPDyn', 'MPPolyBox', 'MPHurkens') fail
    the @ModeP -> ModeL@ boundary guard ('checkModePBoundary',
    'noDynCrossing', 'noPolyBoxCrossing', 'noHurkensCrossing'), while small
    predicative @ModeP@ types promote automatically to 'StratCode'.
-}

-- ---------------------------------------------------------------------------
-- 1. Peano natural order and arithmetic lemmas
-- ---------------------------------------------------------------------------

-- | Reflexivity of 'LE'.
leRefl :: foreach (n :: Nat) -> LE n n
leRefl Zero = LEZero
leRefl (Succ n) = LESucc (leRefl n)

-- | Transitivity of 'LE'.
leTrans :: LE m n -> LE n k -> LE m k
leTrans LEZero _ = LEZero
leTrans (LESucc p) (LESucc q) = LESucc (leTrans p q)

-- | Antisymmetry of 'LE'.
leAntisym :: LE m n -> LE n m -> m :~: n
leAntisym LEZero LEZero = Refl
leAntisym (LESucc p) (LESucc q) = case leAntisym p q of
    Refl -> Refl

-- | Weakening on the right by 'Succ'.
leSuccR :: LE m n -> LE m (Succ n)
leSuccR LEZero = LEZero
leSuccR (LESucc p) = LESucc (leSuccR p)

-- | Only 'Zero' is less than or equal to 'Zero'.
leZeroRight :: LE m Zero -> m :~: Zero
leZeroRight LEZero = Refl

-- | Strict irreflexivity on Peano naturals: @not (Succ n <= n)@.
notLeSuccSelf :: LE (Succ n) n -> Void
notLeSuccSelf (LESucc p) = notLeSuccSelf p

-- | Irreflexivity of 'LTNat'.
ltIrrefl :: LTNat n n -> Void
ltIrrefl = notLeSuccSelf

-- | Transitivity of 'LTNat'.
ltTrans :: LTNat m n -> LTNat n k -> LTNat m k
ltTrans (LESucc p) (LESucc q) = LESucc (leTrans (leSuccR p) q)

-- | Convert strict order 'LTNat' to non-strict 'LE'.
ltToLe :: LTNat m n -> LE m n
ltToLe (LESucc p) = leSuccR p

-- | Combine 'LE' followed by 'LTNat'.
leLtTrans :: LE m n -> LTNat n k -> LTNat m k
leLtTrans p q = leTrans (LESucc p) q

-- | Combine 'LTNat' followed by 'LE'.
ltLeTrans :: LTNat m n -> LE n k -> LTNat m k
ltLeTrans = leTrans

-- | Right identity of 'plus'.
plusZeroR :: foreach (n :: Nat) -> plus n Zero :~: n
plusZeroR Zero = Refl
plusZeroR (Succ n) = case plusZeroR n of
    Refl -> Refl

-- | Right successor law of 'plus'.
plusSuccR :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuccR Zero _ = Refl
plusSuccR (Succ m) n = case plusSuccR m n of
    Refl -> Refl

-- | @m <= m + k@.
lePlusR :: foreach (m :: Nat) (k :: Nat) -> LE m (plus m k)
lePlusR Zero _ = LEZero
lePlusR (Succ m) k = LESucc (lePlusR m k)

-- | @k <= m + k@.
lePlusL :: foreach (m :: Nat) (k :: Nat) -> LE k (plus m k)
lePlusL Zero k = leRefl k
lePlusL (Succ m) k = leSuccR (lePlusL m k)

-- | Monotonicity of 'plus' in both arguments.
lePlusMono :: foreach (m2 :: Nat) -> LE m1 m2 -> LE n1 n2 -> LE (plus m1 n1) (plus m2 n2)
lePlusMono Zero LEZero q = q
lePlusMono (Succ m2) LEZero q = leSuccR (lePlusMono m2 LEZero q)
lePlusMono (Succ m2) (LESucc p) q = LESucc (lePlusMono m2 p q)

-- | Left bound for 'maxNat': @m <= maxNat m n@.
leMaxL :: foreach (m :: Nat) (n :: Nat) -> LE m (maxNat m n)
leMaxL Zero _ = LEZero
leMaxL (Succ m) Zero = LESucc (leRefl m)
leMaxL (Succ m) (Succ n) = LESucc (leMaxL m n)

-- | Right bound for 'maxNat': @n <= maxNat m n@.
leMaxR :: foreach (m :: Nat) (n :: Nat) -> LE n (maxNat m n)
leMaxR Zero n = leRefl n
leMaxR (Succ _) Zero = LEZero
leMaxR (Succ m) (Succ n) = LESucc (leMaxR m n)

-- | Least upper bound property of 'maxNat'.
leMaxLub :: foreach (m :: Nat) (n :: Nat) -> LE m k -> LE n k -> LE (maxNat m n) k
leMaxLub Zero _ _ q = q
leMaxLub (Succ _) Zero p _ = p
leMaxLub (Succ m) (Succ n) (LESucc p) (LESucc q) = LESucc (leMaxLub m n p q)

-- | Monotonicity of 'maxNat' in both arguments.
maxNatMono :: foreach (m1 :: Nat) (n1 :: Nat) (m2 :: Nat) (n2 :: Nat) -> LE m1 m2 -> LE n1 n2 -> LE (maxNat m1 n1) (maxNat m2 n2)
maxNatMono m1 n1 m2 n2 p q =
    leMaxLub m1 n1 (leTrans p (leMaxL m2 n2)) (leTrans q (leMaxR m2 n2))

-- | Idempotence of 'maxNat'.
maxNatIdem :: foreach (n :: Nat) -> maxNat n n :~: n
maxNatIdem Zero = Refl
maxNatIdem (Succ n) = case maxNatIdem n of
    Refl -> Refl

-- | Commutativity of 'maxNat'.
maxNatComm :: foreach (m :: Nat) (n :: Nat) -> maxNat m n :~: maxNat n m
maxNatComm Zero Zero = Refl
maxNatComm Zero (Succ _) = Refl
maxNatComm (Succ _) Zero = Refl
maxNatComm (Succ m) (Succ n) = case maxNatComm m n of
    Refl -> Refl

-- | Associativity of 'maxNat'.
maxNatAssoc :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> maxNat (maxNat a b) c :~: maxNat a (maxNat b c)
maxNatAssoc Zero _ _ = Refl
maxNatAssoc (Succ _) Zero _ = Refl
maxNatAssoc (Succ _) (Succ _) Zero = Refl
maxNatAssoc (Succ a) (Succ b) (Succ c) = case maxNatAssoc a b c of
    Refl -> Refl

-- | Right identity of 'maxNat'.
maxNatZeroR :: foreach (n :: Nat) -> maxNat n Zero :~: n
maxNatZeroR Zero = Refl
maxNatZeroR (Succ _) = Refl

-- | Four-way interchange for 'maxNat': @max (max a b) (max c d) == max (max a c) (max b d)@.
maxNatFourSwap ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) (d :: Nat) ->
    maxNat (maxNat a b) (maxNat c d) :~: maxNat (maxNat a c) (maxNat b d)
maxNatFourSwap a b c d =
    case maxNatAssoc a b (maxNat c d) of
        Refl -> case maxNatAssoc b c d of
            Refl -> case maxNatComm b c of
                Refl -> case maxNatAssoc c b d of
                    Refl -> case maxNatAssoc a c (maxNat b d) of
                        Refl -> Refl

-- | Left-swap for 'maxNat': @max b (max a c) == max a (max b c)@.
maxNatSwap12 ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) ->
    maxNat b (maxNat a c) :~: maxNat a (maxNat b c)
maxNatSwap12 a b c =
    case maxNatAssoc b a c of
        Refl -> case maxNatComm b a of
            Refl -> maxNatAssoc a b c

-- | Decidable 'LE' result.
type DecLE :: Nat -> Nat -> Type
data DecLE m n where
    DecLEYes :: LE m n -> DecLE m n
    DecLENo :: (LE m n -> Void) -> DecLE m n

-- | Decide @LE m n@ constructively.
decLE :: foreach (m :: Nat) (n :: Nat) -> DecLE m n
decLE Zero _ = DecLEYes LEZero
decLE (Succ _) Zero = DecLENo (\p -> case p of {})
decLE (Succ m) (Succ n) = case decLE m n of
    DecLEYes p -> DecLEYes (LESucc p)
    DecLENo noP -> DecLENo (\(LESucc p) -> noP p)

-- | Trichotomy witness for Peano naturals.
type NatCmp :: Nat -> Nat -> Type
data NatCmp m n where
    NatLT :: LTNat m n -> NatCmp m n
    NatEQ :: m :~: n -> NatCmp m n
    NatGT :: LTNat n m -> NatCmp m n

-- | Constructive trichotomy on Peano naturals.
cmpNat :: foreach (m :: Nat) (n :: Nat) -> NatCmp m n
cmpNat Zero Zero = NatEQ Refl
cmpNat Zero (Succ _) = NatLT (LESucc LEZero)
cmpNat (Succ _) Zero = NatGT (LESucc LEZero)
cmpNat (Succ m) (Succ n) = case cmpNat m n of
    NatLT p -> NatLT (LESucc p)
    NatEQ Refl -> NatEQ Refl
    NatGT p -> NatGT (LESucc p)

-- ---------------------------------------------------------------------------
-- 2. Algebraic universe-level expressions and valuation
-- ---------------------------------------------------------------------------

-- | Algebraic universe-level expression matching @GHC.Level@ (@-XStratifiedTypes@).
data LevelExpr
    = L0
    | LUp LevelExpr
    | LMax LevelExpr LevelExpr
    | LVar Nat
    deriving (Eq, Show)

-- | First-order natural-number assignment for level variables.
data LevelEnv
    = EnvZero
    | EnvSpike Nat Nat
    | EnvCons Nat LevelEnv
    deriving (Eq, Show)

-- | Point-spike helper assigning @m@ to @target@ and @Zero@ elsewhere.
spikeNat :: Nat -> Nat -> Nat -> Nat
spikeNat Zero m Zero = m
spikeNat Zero _ (Succ _) = Zero
spikeNat (Succ _) _ Zero = Zero
spikeNat (Succ t) m (Succ x) = spikeNat t m x

-- | Look up a level variable in a 'LevelEnv'.
lookupLevelEnv :: LevelEnv -> Nat -> Nat
lookupLevelEnv EnvZero _ = Zero
lookupLevelEnv (EnvSpike t m) x = spikeNat t m x
lookupLevelEnv (EnvCons val _) Zero = val
lookupLevelEnv (EnvCons _ rest) (Succ k) = lookupLevelEnv rest k

-- | Natural-number denotation of a 'LevelExpr' under a variable assignment @env@.
evalLevel :: LevelEnv -> LevelExpr -> Nat
evalLevel _ L0 = Zero
evalLevel env (LUp u) = Succ (evalLevel env u)
evalLevel env (LMax u v) = maxNat (evalLevel env u) (evalLevel env v)
evalLevel env (LVar v) = lookupLevelEnv env v

-- | Universal semantic entailment: @evalLevel env u <= evalLevel env v@ for all @env@.
type SemLevelLe :: LevelExpr -> LevelExpr -> Type
type SemLevelLe u v = foreach (env :: LevelEnv) -> LE (evalLevel env u) (evalLevel env v)

-- | Universal semantic equivalence: @evalLevel env u == evalLevel env v@ for all @env@.
type SemLevelEq :: LevelExpr -> LevelExpr -> Type
type SemLevelEq u v = foreach (env :: LevelEnv) -> evalLevel env u :~: evalLevel env v

{- | Syntactic universe-level entailment judgment @u <= v@ mirroring the solver
rules and @LUp@-over-@LMax@ distributivity of @-XStratifiedTypes@ (@GHC.Core.Level@).
-}
type LevelLe :: LevelExpr -> LevelExpr -> Type
data LevelLe u v where
    LLRefl :: LevelLe u u
    LLZero :: LevelLe L0 u
    LLUp :: LevelLe u (LUp u)
    LLTrans :: foreach (mid :: LevelExpr) -> LevelLe u mid -> LevelLe mid w -> LevelLe u w
    LLUpMono :: LevelLe u v -> LevelLe (LUp u) (LUp v)
    LLUpCancel :: LevelLe (LUp u) (LUp v) -> LevelLe u v
    LLMaxL :: LevelLe u (LMax u v)
    LLMaxR :: LevelLe v (LMax u v)
    LLMaxLub :: LevelLe u w -> LevelLe v w -> LevelLe (LMax u v) w
    LLUpMaxDist :: LevelLe (LUp (LMax u v)) (LMax (LUp u) (LUp v))

-- | Soundness of syntactic 'LevelLe' with respect to natural-number valuation.
levelLeSound :: foreach (u :: LevelExpr) (v :: LevelExpr) -> LevelLe u v -> SemLevelLe u v
levelLeSound u v p env = case p of
    LLRefl -> leRefl (evalLevel env u)
    LLZero -> LEZero
    LLUp -> leSuccR (leRefl (evalLevel env u))
    LLTrans mid p1 p2 -> leTrans (levelLeSound u mid p1 env) (levelLeSound mid v p2 env)
    LLUpMono q -> case u of
        LUp u0 -> case v of
            LUp v0 -> LESucc (levelLeSound u0 v0 q env)
    LLUpCancel q -> case levelLeSound (LUp u) (LUp v) q env of
        LESucc r -> r
    LLMaxL -> case v of
        LMax _ v2 -> leMaxL (evalLevel env u) (evalLevel env v2)
    LLMaxR -> case v of
        LMax v1 _ -> leMaxR (evalLevel env v1) (evalLevel env u)
    LLMaxLub p1 p2 -> case u of
        LMax u1 u2 -> leMaxLub (evalLevel env u1) (evalLevel env u2) (levelLeSound u1 v p1 env) (levelLeSound u2 v p2 env)
    LLUpMaxDist -> case u of
        LUp u0 -> case u0 of
            LMax u1 u2 -> leRefl (Succ (maxNat (evalLevel env u1) (evalLevel env u2)))

-- | Semantic strict irreflexivity: @not (forall env. eval env (LUp u) <= eval env u)@.
semLevelLeNotUpSelf :: foreach (u :: LevelExpr) -> SemLevelLe (LUp u) u -> Void
semLevelLeNotUpSelf _ h = notLeSuccSelf (h EnvZero)

-- | Syntactic strict irreflexivity: @LUp u <= u@ is uninhabited (blocks @U u : U u@).
levelLeNotUpSelf :: foreach (u :: LevelExpr) -> LevelLe (LUp u) u -> Void
levelLeNotUpSelf u p = semLevelLeNotUpSelf u (levelLeSound (LUp u) u p)

{- | Proposition 9.26 bridge (Aram Hăvărneanu, Adjoint Logic, manuscript,
December 2026): a strict level gap @not (e1 >= e0)@ in a dual mode theory
blocks combining level-1 hypotheses with level-0 conclusions, justifying why
'LevelExpr' is an algebraic index sort orthogonal to modes.
-}
levelGapNoCompat ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {dual :: mode %Unmatchable -> mode} {hasRule :: StructRule -> mode -> Type} {e0 :: mode}.
    DualModeTheory mode ge dual hasRule ->
    foreach (e1 :: mode) ->
    (ge e1 e0 -> Void) ->
    Compat ge dual (dual e1) e0 ->
    Void
levelGapNoCompat = prop926NoStrictGap

-- ---------------------------------------------------------------------------
-- 3. Canonical ACUI normal forms and decidable semilattice solver
-- ---------------------------------------------------------------------------

-- | One shifted variable atom @v + c@ inside a canonical 'LevelNF'.
data VarOff = MkVarOff Nat Nat
    deriving (Eq, Show)

{- | Canonical ACUI normal form @max(c0, v_1 + c_1, ..., v_k + c_k)@ with
variables strictly ascending and @c0@ saturated above all @c_i@.
See Note [Canonical ACUI Normal Forms for Universe Levels].
-}
data LevelNF = MkLevelNF Nat [VarOff]
    deriving (Eq, Show)

-- | Constant floor of a 'LevelNF'.
nfConst :: LevelNF -> Nat
nfConst (MkLevelNF c0 _) = c0

-- | Sorted shifted-variable list of a 'LevelNF'.
nfVars :: LevelNF -> [VarOff]
nfVars (MkLevelNF _ vs) = vs

-- | Evaluate a list of shifted variables under @env@.
evalVars :: LevelEnv -> [VarOff] -> Nat
evalVars _ [] = Zero
evalVars env (MkVarOff v c : rest) = maxNat (plus (lookupLevelEnv env v) c) (evalVars env rest)

-- | Evaluate a canonical 'LevelNF' under @env@.
evalNF :: LevelEnv -> LevelNF -> Nat
evalNF env (MkLevelNF c0 vs) = maxNat c0 (evalVars env vs)

-- | Shift every variable offset in a list by @+1@.
nfUpVars :: [VarOff] -> [VarOff]
nfUpVars [] = []
nfUpVars (MkVarOff v c : rest) = MkVarOff v (Succ c) : nfUpVars rest

-- | Canonical successor on 'LevelNF'.
nfUp :: LevelNF -> LevelNF
nfUp (MkLevelNF c0 vs) = MkLevelNF (Succ c0) (nfUpVars vs)

-- | Compare two 'Nat' values for total merging of sorted 'VarOff' lists.
cmpNatOrd :: Nat -> Nat -> Ordering
cmpNatOrd Zero Zero = EQ
cmpNatOrd Zero (Succ _) = LT
cmpNatOrd (Succ _) Zero = GT
cmpNatOrd (Succ m) (Succ n) = cmpNatOrd m n

-- | Non-recursive dispatch step for 'insertVar'.
insertVarStep :: Ordering -> Nat -> Nat -> Nat -> Nat -> [VarOff] -> [VarOff] -> [VarOff]
insertVarStep LT v c w d rest _ = MkVarOff v c : MkVarOff w d : rest
insertVarStep EQ v c _ d rest _ = MkVarOff v (maxNat c d) : rest
insertVarStep GT _ _ w d _ recRest = MkVarOff w d : recRest

-- | Insert a shifted variable atom @(v, c)@ into a sorted 'VarOff' list.
insertVar :: Nat -> Nat -> [VarOff] -> [VarOff]
insertVar v c [] = [MkVarOff v c]
insertVar v c (MkVarOff w d : rest) =
    insertVarStep (cmpNatOrd v w) v c w d rest (insertVar v c rest)

-- | Merge two sorted 'VarOff' lists, taking 'maxNat' on shared variable keys.
mergeVars :: [VarOff] -> [VarOff] -> [VarOff]
mergeVars [] ys = ys
mergeVars (MkVarOff v c : xs) ys = insertVar v c (mergeVars xs ys)

-- | Canonical join on 'LevelNF'.
nfMax :: LevelNF -> LevelNF -> LevelNF
nfMax (MkLevelNF c1 vs1) (MkLevelNF c2 vs2) = MkLevelNF (maxNat c1 c2) (mergeVars vs1 vs2)

-- | Normalize any 'LevelExpr' to its canonical ACUI 'LevelNF'.
normLevel :: LevelExpr -> LevelNF
normLevel L0 = MkLevelNF Zero []
normLevel (LVar v) = MkLevelNF Zero [MkVarOff v Zero]
normLevel (LUp u) = nfUp (normLevel u)
normLevel (LMax u v) = nfMax (normLevel u) (normLevel v)

-- | Witness that every variable key in @vs@ is strictly greater than @v@.
type AllGt :: Nat -> [VarOff] -> Type
data AllGt v vs where
    AGNil :: AllGt v '[]
    AGCons :: LTNat v w -> AllGt v rest -> AllGt v (MkVarOff w c : rest)

-- | Witness that variable keys in @vs@ are strictly ascending.
type SortedVars :: [VarOff] -> Type
data SortedVars vs where
    SVNil :: SortedVars '[]
    SVCons :: AllGt v rest -> SortedVars rest -> SortedVars (MkVarOff v c : rest)

-- | Witness that every variable offset @c@ in @vs@ is at most the floor @c0@.
type AllLeConst :: Nat -> [VarOff] -> Type
data AllLeConst c0 vs where
    ALCNil :: AllLeConst c0 '[]
    ALCCons :: LE c c0 -> AllLeConst c0 rest -> AllLeConst c0 (MkVarOff v c : rest)

-- | Combined canonical invariant for 'LevelNF'.
type CanonicalNF :: LevelNF -> Type
data CanonicalNF nf where
    MkCanonicalNF :: SortedVars vs -> AllLeConst c0 vs -> CanonicalNF (MkLevelNF c0 vs)

-- | Monotonicity of 'AllGt' when lowering the lower bound.
allGtDown :: LTNat u v -> AllGt v vs -> AllGt u vs
allGtDown _ AGNil = AGNil
allGtDown p (AGCons q rest) = AGCons (ltTrans p q) (allGtDown p rest)

-- | Monotonicity of 'AllLeConst' when raising the constant floor.
allLeConstUp :: LE c1 c2 -> AllLeConst c1 vs -> AllLeConst c2 vs
allLeConstUp _ ALCNil = ALCNil
allLeConstUp p (ALCCons q rest) = ALCCons (leTrans q p) (allLeConstUp p rest)

-- | 'nfUpVars' preserves 'AllGt'.
nfUpAllGt :: foreach (vs :: [VarOff]) -> AllGt v vs -> AllGt v (nfUpVars vs)
nfUpAllGt [] AGNil = AGNil
nfUpAllGt (MkVarOff _ _ : rest) (AGCons p ag) = AGCons p (nfUpAllGt rest ag)

-- | 'nfUpVars' preserves 'SortedVars'.
nfUpSorted :: foreach (vs :: [VarOff]) -> SortedVars vs -> SortedVars (nfUpVars vs)
nfUpSorted [] SVNil = SVNil
nfUpSorted (MkVarOff _ _ : rest) (SVCons ag sv) = SVCons (nfUpAllGt rest ag) (nfUpSorted rest sv)

-- | 'nfUpVars' preserves constant-floor saturation under @+1@.
nfUpAllLeConst :: foreach (vs :: [VarOff]) -> AllLeConst c0 vs -> AllLeConst (Succ c0) (nfUpVars vs)
nfUpAllLeConst [] ALCNil = ALCNil
nfUpAllLeConst (MkVarOff _ _ : rest) (ALCCons p alc) = ALCCons (LESucc p) (nfUpAllLeConst rest alc)

-- | Helper establishing 'cmpNatOrd' agrees with 'NatLT'.
cmpNatOrdLT :: LTNat m n -> cmpNatOrd m n :~: LT
cmpNatOrdLT (LESucc LEZero) = Refl
cmpNatOrdLT (LESucc p@(LESucc _)) = cmpNatOrdLT p

-- | Helper establishing 'cmpNatOrd' agrees with 'Refl'.
cmpNatOrdEQ :: foreach (n :: Nat) -> cmpNatOrd n n :~: EQ
cmpNatOrdEQ Zero = Refl
cmpNatOrdEQ (Succ n) = cmpNatOrdEQ n

-- | Helper establishing 'cmpNatOrd' agrees with 'NatGT'.
cmpNatOrdGT :: LTNat n m -> cmpNatOrd m n :~: GT
cmpNatOrdGT (LESucc LEZero) = Refl
cmpNatOrdGT (LESucc p@(LESucc _)) = cmpNatOrdGT p

-- | 'insertVar' preserves 'AllGt'.
insertVarAllGt ::
    foreach (v :: Nat) (c :: Nat) (ys :: [VarOff]) ->
    LTNat u v ->
    AllGt u ys ->
    AllGt u (insertVar v c ys)
insertVarAllGt _ _ [] uLtV AGNil = AGCons uLtV AGNil
insertVarAllGt v c (MkVarOff w _ : rest) uLtV (AGCons uLtW agRest) =
    case cmpNat v w of
        NatLT vLtW -> case cmpNatOrdLT vLtW of
            Refl -> AGCons uLtV (AGCons uLtW agRest)
        NatEQ Refl -> case cmpNatOrdEQ v of
            Refl -> AGCons uLtV agRest
        NatGT wLtV -> case cmpNatOrdGT wLtV of
            Refl -> AGCons uLtW (insertVarAllGt v c rest uLtV agRest)

-- | 'insertVar' preserves 'SortedVars'.
insertVarSorted ::
    foreach (v :: Nat) (c :: Nat) (ys :: [VarOff]) ->
    SortedVars ys ->
    SortedVars (insertVar v c ys)
insertVarSorted _ _ [] SVNil = SVCons AGNil SVNil
insertVarSorted v c (MkVarOff w _ : rest) (SVCons agRest svRest) =
    case cmpNat v w of
        NatLT vLtW -> case cmpNatOrdLT vLtW of
            Refl -> SVCons (AGCons vLtW (allGtDown vLtW agRest)) (SVCons agRest svRest)
        NatEQ Refl -> case cmpNatOrdEQ v of
            Refl -> SVCons agRest svRest
        NatGT wLtV -> case cmpNatOrdGT wLtV of
            Refl -> SVCons (insertVarAllGt v c rest wLtV agRest) (insertVarSorted v c rest svRest)

-- | 'insertVar' preserves constant-floor saturation.
insertVarAllLeConst ::
    foreach (c0 :: Nat) (v :: Nat) (c :: Nat) (ys :: [VarOff]) ->
    LE c c0 ->
    AllLeConst c0 ys ->
    AllLeConst c0 (insertVar v c ys)
insertVarAllLeConst _ _ _ [] cLe ALCNil = ALCCons cLe ALCNil
insertVarAllLeConst c0 v c (MkVarOff w d : rest) cLe (ALCCons dLe alcRest) =
    case cmpNat v w of
        NatLT vLtW -> case cmpNatOrdLT vLtW of
            Refl -> ALCCons cLe (ALCCons dLe alcRest)
        NatEQ Refl -> case cmpNatOrdEQ v of
            Refl -> ALCCons (leMaxLub c d cLe dLe) alcRest
        NatGT wLtV -> case cmpNatOrdGT wLtV of
            Refl -> ALCCons dLe (insertVarAllLeConst c0 v c rest cLe alcRest)

-- | 'mergeVars' preserves 'SortedVars'.
mergeVarsSorted ::
    foreach (xs :: [VarOff]) (ys :: [VarOff]) ->
    SortedVars xs ->
    SortedVars ys ->
    SortedVars (mergeVars xs ys)
mergeVarsSorted [] _ SVNil svY = svY
mergeVarsSorted (MkVarOff v c : xs) ys (SVCons _ svX) svY =
    insertVarSorted v c (mergeVars xs ys) (mergeVarsSorted xs ys svX svY)

-- | 'mergeVars' preserves constant-floor saturation under 'maxNat'.
mergeVarsAllLeConst ::
    foreach (c1 :: Nat) (c2 :: Nat) (xs :: [VarOff]) (ys :: [VarOff]) ->
    AllLeConst c1 xs ->
    AllLeConst c2 ys ->
    AllLeConst (maxNat c1 c2) (mergeVars xs ys)
mergeVarsAllLeConst c1 c2 [] _ ALCNil alcY = allLeConstUp (leMaxR c1 c2) alcY
mergeVarsAllLeConst c1 c2 (MkVarOff v c : xs) ys (ALCCons p alcX) alcY =
    insertVarAllLeConst
        (maxNat c1 c2)
        v
        c
        (mergeVars xs ys)
        (leTrans p (leMaxL c1 c2))
        (mergeVarsAllLeConst c1 c2 xs ys alcX alcY)

-- | Every normalized 'LevelExpr' satisfies the canonical normal form invariant.
normLevelCanonical :: foreach (u :: LevelExpr) -> CanonicalNF (normLevel u)
normLevelCanonical L0 = MkCanonicalNF SVNil ALCNil
normLevelCanonical (LVar _) = MkCanonicalNF (SVCons AGNil SVNil) (ALCCons LEZero ALCNil)
normLevelCanonical (LUp u) = case inspect normLevel u of
    Reveal nf Refl -> case nf of
        MkLevelNF _ vs -> case normLevelCanonical u of
            MkCanonicalNF sv alc -> MkCanonicalNF (nfUpSorted vs sv) (nfUpAllLeConst vs alc)
normLevelCanonical (LMax u v) = case inspect normLevel u of
    Reveal nf1 Refl -> case inspect normLevel v of
        Reveal nf2 Refl -> case nf1 of
            MkLevelNF c1 vs1 -> case nf2 of
                MkLevelNF c2 vs2 ->
                    case (normLevelCanonical u, normLevelCanonical v) of
                        (MkCanonicalNF sv1 alc1, MkCanonicalNF sv2 alc2) ->
                            MkCanonicalNF (mergeVarsSorted vs1 vs2 sv1 sv2) (mergeVarsAllLeConst c1 c2 vs1 vs2 alc1 alc2)

-- | Distributivity of 'plus' over 'maxNat' on the right.
plusMaxDist :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> plus a (maxNat b c) :~: maxNat (plus a b) (plus a c)
plusMaxDist Zero _ _ = Refl
plusMaxDist (Succ a) b c = case plusMaxDist a b c of
    Refl -> Refl

-- | Semantic correctness of 'nfUpVars': shifts variable evaluation by @+1@.
evalNFUpVars ::
    foreach (env :: LevelEnv) (c0 :: Nat) (vs :: [VarOff]) ->
    maxNat (Succ c0) (evalVars env (nfUpVars vs)) :~: Succ (maxNat c0 (evalVars env vs))
evalNFUpVars _ c0 [] = case maxNatZeroR c0 of
    Refl -> Refl
evalNFUpVars env c0 (MkVarOff v c : rest) =
    case plusSuccR (lookupLevelEnv env v) c of
        Refl -> case maxNatAssoc (Succ c0) (Succ (plus (lookupLevelEnv env v) c)) (evalVars env (nfUpVars rest)) of
            Refl -> case evalNFUpVars env (maxNat c0 (plus (lookupLevelEnv env v) c)) rest of
                Refl -> case maxNatAssoc c0 (plus (lookupLevelEnv env v) c) (evalVars env rest) of
                    Refl -> Refl

-- | Semantic correctness of 'insertVar': preserves pointwise 'maxNat'.
evalInsertVar ::
    foreach (env :: LevelEnv) (v :: Nat) (c :: Nat) (ys :: [VarOff]) ->
    evalVars env (insertVar v c ys) :~: maxNat (plus (lookupLevelEnv env v) c) (evalVars env ys)
evalInsertVar _ _ _ [] = Refl
evalInsertVar env v c (MkVarOff w d : rest) =
    case cmpNat v w of
        NatLT vLtW -> case cmpNatOrdLT vLtW of
            Refl -> Refl
        NatEQ Refl -> case cmpNatOrdEQ v of
            Refl -> case plusMaxDist (lookupLevelEnv env v) c d of
                Refl -> maxNatAssoc (plus (lookupLevelEnv env v) c) (plus (lookupLevelEnv env v) d) (evalVars env rest)
        NatGT wLtV -> case cmpNatOrdGT wLtV of
            Refl -> case evalInsertVar env v c rest of
                Refl -> maxNatSwap12 (plus (lookupLevelEnv env v) c) (plus (lookupLevelEnv env w) d) (evalVars env rest)

-- | Semantic correctness of 'mergeVars': preserves pointwise 'maxNat'.
evalMergeVars ::
    foreach (env :: LevelEnv) (xs :: [VarOff]) (ys :: [VarOff]) ->
    evalVars env (mergeVars xs ys) :~: maxNat (evalVars env xs) (evalVars env ys)
evalMergeVars _ [] _ = Refl
evalMergeVars env (MkVarOff v c : xs) ys =
    case evalInsertVar env v c (mergeVars xs ys) of
        Refl -> case evalMergeVars env xs ys of
            Refl -> case maxNatAssoc (plus (lookupLevelEnv env v) c) (evalVars env xs) (evalVars env ys) of
                Refl -> Refl

-- | Semantic correctness of 'normLevel': normalization preserves denotation for every @env@.
evalNormLevel ::
    foreach (env :: LevelEnv) (u :: LevelExpr) ->
    evalNF env (normLevel u) :~: evalLevel env u
evalNormLevel _ L0 = Refl
evalNormLevel env (LVar v) = case plusZeroR (lookupLevelEnv env v) of
    Refl -> maxNatZeroR (lookupLevelEnv env v)
evalNormLevel env (LUp u) = case inspect normLevel u of
    Reveal nf Refl -> case nf of
        MkLevelNF c0 vs -> case evalNormLevel env u of
            Refl -> evalNFUpVars env c0 vs
evalNormLevel env (LMax u v) = case inspect normLevel u of
    Reveal nf1 Refl -> case inspect normLevel v of
        Reveal nf2 Refl -> case nf1 of
            MkLevelNF c1 vs1 -> case nf2 of
                MkLevelNF c2 vs2 ->
                    case (evalNormLevel env u, evalNormLevel env v) of
                        (Refl, Refl) -> case evalMergeVars env vs1 vs2 of
                            Refl -> maxNatFourSwap c1 c2 (evalVars env vs1) (evalVars env vs2)

-- | Witness that variable @v@ appears in @vs@ with an offset @d >= c@.
type VarBoundIn :: Nat -> Nat -> [VarOff] -> Type
data VarBoundIn v c vs where
    VBHere :: LE c d -> VarBoundIn v c (MkVarOff v d : rest)
    VBThere :: VarBoundIn v c rest -> VarBoundIn v c (vo : rest)

-- | Pointwise domination of every shifted variable in @xs@ by some entry in @ys@.
type VarsLe :: [VarOff] -> [VarOff] -> Type
data VarsLe xs ys where
    VLNil :: VarsLe '[] ys
    VLCons :: VarBoundIn v c ys -> VarsLe rest ys -> VarsLe (MkVarOff v c : rest) ys

-- | Canonical ordering between 'LevelNF' values.
type NFLe :: LevelNF -> LevelNF -> Type
data NFLe nf1 nf2 where
    MkNFLe :: LE c1 c2 -> VarsLe vs1 vs2 -> NFLe (MkLevelNF c1 vs1) (MkLevelNF c2 vs2)

-- | Helper: @VarsLe@ is monotonic under prefixing.
varsLeWeaken :: VarsLe xs ys -> VarsLe xs (vo : ys)
varsLeWeaken VLNil = VLNil
varsLeWeaken (VLCons vb rest) = VLCons (VBThere vb) (varsLeWeaken rest)

-- | Reflexivity of 'VarsLe'.
varsLeRefl :: foreach (vs :: [VarOff]) -> VarsLe vs vs
varsLeRefl [] = VLNil
varsLeRefl (MkVarOff _ c : rest) = VLCons (VBHere (leRefl c)) (varsLeWeaken (varsLeRefl rest))

-- | Reflexivity of 'NFLe'.
nfLeRefl :: foreach (nf :: LevelNF) -> NFLe nf nf
nfLeRefl (MkLevelNF c0 vs) = MkNFLe (leRefl c0) (varsLeRefl vs)

-- | Lowering the required offset in 'VarBoundIn'.
varBoundLower :: LE c1 c2 -> VarBoundIn v c2 zs -> VarBoundIn v c1 zs
varBoundLower p (VBHere q) = VBHere (leTrans p q)
varBoundLower p (VBThere vb) = VBThere (varBoundLower p vb)

-- | Transitivity of 'VarBoundIn' through 'VarsLe'.
varBoundTrans :: VarBoundIn v c ys -> VarsLe ys zs -> VarBoundIn v c zs
varBoundTrans (VBHere p) (VLCons vb _) = varBoundLower p vb
varBoundTrans (VBThere vb) (VLCons _ rest) = varBoundTrans vb rest

-- | Transitivity of 'VarsLe'.
varsLeTrans :: VarsLe xs ys -> VarsLe ys zs -> VarsLe xs zs
varsLeTrans VLNil _ = VLNil
varsLeTrans (VLCons vb rest) yz = VLCons (varBoundTrans vb yz) (varsLeTrans rest yz)

-- | Transitivity of 'NFLe'.
nfLeTrans :: NFLe a b -> NFLe b c -> NFLe a c
nfLeTrans (MkNFLe p1 v1) (MkNFLe p2 v2) = MkNFLe (leTrans p1 p2) (varsLeTrans v1 v2)

-- | Soundness of 'VarBoundIn' under any valuation @env@.
varBoundSound :: foreach (env :: LevelEnv) (v :: Nat) (c :: Nat) (vs :: [VarOff]) -> VarBoundIn v c vs -> LE (plus (lookupLevelEnv env v) c) (evalVars env vs)
varBoundSound env v _ (MkVarOff _ d : rest) (VBHere p) =
    leTrans (lePlusMono (lookupLevelEnv env v) (leRefl (lookupLevelEnv env v)) p) (leMaxL (plus (lookupLevelEnv env v) d) (evalVars env rest))
varBoundSound env v c (MkVarOff w d : rest) (VBThere vb) =
    leTrans (varBoundSound env v c rest vb) (leMaxR (plus (lookupLevelEnv env w) d) (evalVars env rest))

-- | Soundness of 'VarsLe' under any valuation @env@.
varsLeSound :: foreach (env :: LevelEnv) (xs :: [VarOff]) (ys :: [VarOff]) -> VarsLe xs ys -> LE (evalVars env xs) (evalVars env ys)
varsLeSound _ [] _ VLNil = LEZero
varsLeSound env (MkVarOff v c : rest) ys (VLCons vb restVL) =
    leMaxLub (plus (lookupLevelEnv env v) c) (evalVars env rest) (varBoundSound env v c ys vb) (varsLeSound env rest ys restVL)

-- | Soundness of 'NFLe' with respect to natural-number valuation.
nfLeSound :: foreach (env :: LevelEnv) (a :: LevelNF) (b :: LevelNF) -> NFLe a b -> LE (evalNF env a) (evalNF env b)
nfLeSound env (MkLevelNF c1 vs1) (MkLevelNF c2 vs2) (MkNFLe p vl) =
    maxNatMono c1 (evalVars env vs1) c2 (evalVars env vs2) p (varsLeSound env vs1 vs2 vl)

-- | Under 'EnvZero', any saturated 'LevelNF' evaluates to at most its constant floor @c0@.
evalVarsZeroLe :: foreach (vs :: [VarOff]) -> AllLeConst c0 vs -> LE (evalVars EnvZero vs) c0
evalVarsZeroLe [] ALCNil = LEZero
evalVarsZeroLe (MkVarOff _ c : rest) (ALCCons p restALC) =
    leMaxLub c (evalVars EnvZero rest) p (evalVarsZeroLe rest restALC)

-- | Value of 'spikeNat' at its own target variable.
spikeEnvHit :: foreach (target :: Nat) (m :: Nat) -> spikeNat target m target :~: m
spikeEnvHit Zero _ = Refl
spikeEnvHit (Succ t) m = spikeEnvHit t m

-- | Value of 'spikeNat' away from its target variable (less-than case).
spikeEnvMissLT :: foreach (x :: Nat) (target :: Nat) (m :: Nat) -> LTNat x target -> spikeNat target m x :~: Zero
spikeEnvMissLT Zero (Succ _) _ (LESucc LEZero) = Refl
spikeEnvMissLT (Succ x) (Succ t) m (LESucc p) = spikeEnvMissLT x t m p

-- | Value of 'spikeNat' away from its target variable (greater-than case).
spikeEnvMissGT :: foreach (target :: Nat) (x :: Nat) (m :: Nat) -> LTNat target x -> spikeNat target m x :~: Zero
spikeEnvMissGT Zero (Succ _) _ (LESucc LEZero) = Refl
spikeEnvMissGT (Succ t) (Succ x) m (LESucc p) = spikeEnvMissGT t x m p

-- | Binary sum helper internal to Peano linear-order splitting.
data SplitOr a b = Left' a | Right' b

-- | Totality of Peano order from negated 'LE'.
notLeToGe :: foreach (m :: Nat) (n :: Nat) -> (LE m n -> Void) -> LE n m
notLeToGe m n noLe = case cmpNat m n of
    NatLT lt -> case noLe (ltToLe lt) of {}
    NatEQ Refl -> case noLe (leRefl m) of {}
    NatGT gt -> ltToLe gt

-- | Linear order splitting for 'maxNat': if @a <= max(b, c)@ then @a <= b@ or @a <= c@.
leMaxOr :: foreach (a :: Nat) (b :: Nat) (c :: Nat) -> LE a (maxNat b c) -> SplitOr (LE a b) (LE a c)
leMaxOr _ b c h = case decLE b c of
    DecLEYes bLeC -> Right' (leTrans h (leMaxLub b c bLeC (leRefl c)))
    DecLENo noBLeC -> Left' (leTrans h (leMaxLub b c (leRefl b) (notLeToGe b c noBLeC)))

-- | Left cancellation of 'plus' under 'LE'.
plusCancelL :: foreach (k :: Nat) -> LE (plus k m) (plus k n) -> LE m n
plusCancelL Zero p = p
plusCancelL (Succ k) (LESucc p) = plusCancelL k p

-- | Extract a 'VarBoundIn' witness from a point-spike evaluation bound.
extractVarBound ::
    foreach (v :: Nat) (c :: Nat) (k :: Nat) (ys :: [VarOff]) ->
    AllLeConst k ys ->
    LE (plus (Succ k) c) (maxNat k (evalVars (EnvSpike v (Succ k)) ys)) ->
    VarBoundIn v c ys
extractVarBound _ c k [] ALCNil h =
    case maxNatZeroR k of
        Refl -> case notLeSuccSelf (leTrans (lePlusR (Succ k) c) h) of {}
extractVarBound v c k (MkVarOff w d : rest) (ALCCons dLeK alcRest) h =
    let restVal = evalVars (EnvSpike v (Succ k)) rest
     in case cmpNat v w of
            NatEQ Refl -> case spikeEnvHit v (Succ k) of
                Refl -> case decLE c d of
                    DecLEYes cLeD -> VBHere cLeD
                    DecLENo noCLeD ->
                        let hSwap :: LE (plus (Succ k) c) (maxNat (plus (Succ k) d) (maxNat k restVal))
                            hSwap = case maxNatSwap12 (plus (Succ k) d) k restVal of
                                Refl -> h
                         in case leMaxOr (plus (Succ k) c) (plus (Succ k) d) (maxNat k restVal) hSwap of
                                Left' p -> case noCLeD (plusCancelL (Succ k) p) of {}
                                Right' q -> VBThere (extractVarBound v c k rest alcRest q)
            NatLT vLtW -> case spikeEnvMissGT v w (Succ k) vLtW of
                Refl ->
                    let h' :: LE (plus (Succ k) c) (maxNat k restVal)
                        h' = leTrans h (leMaxLub k (maxNat d restVal) (leMaxL k restVal) (leMaxLub d restVal (leTrans dLeK (leMaxL k restVal)) (leMaxR k restVal)))
                     in VBThere (extractVarBound v c k rest alcRest h')
            NatGT wLtV -> case spikeEnvMissLT w v (Succ k) wLtV of
                Refl ->
                    let h' :: LE (plus (Succ k) c) (maxNat k restVal)
                        h' = leTrans h (leMaxLub k (maxNat d restVal) (leMaxL k restVal) (leMaxLub d restVal (leTrans dLeK (leMaxL k restVal)) (leMaxR k restVal)))
                     in VBThere (extractVarBound v c k rest alcRest h')

-- | Completeness of 'NFLe': semantic entailment between canonical normal forms implies 'NFLe'.
nfLeComplete ::
    foreach (a :: LevelNF) (b :: LevelNF) ->
    CanonicalNF a ->
    CanonicalNF b ->
    (foreach (env :: LevelEnv) -> LE (evalNF env a) (evalNF env b)) ->
    NFLe a b
nfLeComplete (MkLevelNF c1 vs1) (MkLevelNF c2 vs2) (MkCanonicalNF _ _) (MkCanonicalNF _ alc2) sem =
    let c1LeC2 :: LE c1 c2
        c1LeC2 = leTrans (leMaxL c1 (evalVars EnvZero vs1)) (leTrans (sem EnvZero) (leMaxLub c2 (evalVars EnvZero vs2) (leRefl c2) (evalVarsZeroLe vs2 alc2)))
        vl :: VarsLe vs1 vs2
        vl = go vs1 (\env -> leTrans (leMaxR c1 (evalVars env vs1)) (sem env))
     in MkNFLe c1LeC2 vl
  where
    go ::
        foreach (xs :: [VarOff]) ->
        (foreach (env :: LevelEnv) -> LE (evalVars env xs) (evalNF env (MkLevelNF c2 vs2))) ->
        VarsLe xs vs2
    go [] _ = VLNil
    go (MkVarOff v c : rest) h =
        let hv :: LE (plus (Succ c2) c) (maxNat c2 (evalVars (EnvSpike v (Succ c2)) vs2))
            hv = case spikeEnvHit v (Succ c2) of
                Refl -> leTrans (leMaxL (plus (Succ c2) c) (evalVars (EnvSpike v (Succ c2)) rest)) (h (EnvSpike v (Succ c2)))
         in VLCons
                (extractVarBound v c c2 vs2 alc2 hv)
                (go rest (\env -> leTrans (leMaxR (plus (lookupLevelEnv env v) c) (evalVars env rest)) (h env)))

-- | A variable strictly below all keys in @vs@ cannot occur in @vs@.
allGtNoBound :: AllGt v vs -> VarBoundIn v c vs -> Void
allGtNoBound AGNil vb = case vb of {}
allGtNoBound (AGCons vLtW _) (VBHere _) = ltIrrefl vLtW
allGtNoBound (AGCons _ rest) (VBThere vb) = allGtNoBound rest vb

-- | A variable strictly below @w@ cannot occur in @MkVarOff w d : rest@ when @AllGt w rest@.
ltNoBound :: LTNat v w -> AllGt w rest -> VarBoundIn v c (MkVarOff w d : rest) -> Void
ltNoBound vLtW _ (VBHere _) = ltIrrefl vLtW
ltNoBound vLtW ag (VBThere vb) = allGtNoBound (allGtDown vLtW ag) vb

-- | Peel the head of a 'VarsLe' when the head key @v@ cannot occur in @xs@.
peelVarsLe :: AllGt v xs -> VarsLe xs (MkVarOff v d : ys) -> VarsLe xs ys
peelVarsLe AGNil VLNil = VLNil
peelVarsLe (AGCons vLtW agRest) (VLCons vb rest) =
    let vb' = case vb of
            VBHere _ -> case ltIrrefl vLtW of {}
            VBThere vbTail -> vbTail
     in VLCons vb' (peelVarsLe agRest rest)

-- | Antisymmetry of 'VarsLe' on strictly sorted 'VarOff' lists.
varsLeAntisym ::
    foreach (xs :: [VarOff]) (ys :: [VarOff]) ->
    SortedVars xs ->
    SortedVars ys ->
    VarsLe xs ys ->
    VarsLe ys xs ->
    xs :~: ys
varsLeAntisym [] [] SVNil SVNil _ _ = Refl
varsLeAntisym [] (MkVarOff _ _ : _) SVNil (SVCons _ _) _ (VLCons vb _) = case vb of {}
varsLeAntisym (MkVarOff _ _ : _) [] (SVCons _ _) SVNil (VLCons vb _) _ = case vb of {}
varsLeAntisym (MkVarOff v1 _ : xs) (MkVarOff v2 _ : ys) (SVCons agX svX) (SVCons agY svY) (VLCons vbXY restXY) (VLCons vbYX restYX) =
    case cmpNat v1 v2 of
        NatLT v1LtV2 -> case ltNoBound v1LtV2 agY vbXY of {}
        NatGT v2LtV1 -> case ltNoBound v2LtV1 agX vbYX of {}
        NatEQ Refl ->
            case (vbXY, vbYX) of
                (VBHere c1LeC2, VBHere c2LeC1) -> case leAntisym c1LeC2 c2LeC1 of
                    Refl -> case varsLeAntisym xs ys svX svY (peelVarsLe agX restXY) (peelVarsLe agY restYX) of
                        Refl -> Refl
                (VBThere vbTail, _) -> case allGtNoBound agY vbTail of {}
                (_, VBThere vbTail) -> case allGtNoBound agX vbTail of {}

-- | Antisymmetry of 'NFLe' on canonical normal forms.
nfLeAntisym :: foreach (a :: LevelNF) (b :: LevelNF) -> CanonicalNF a -> CanonicalNF b -> NFLe a b -> NFLe b a -> a :~: b
nfLeAntisym (MkLevelNF _ vs1) (MkLevelNF _ vs2) (MkCanonicalNF sv1 _) (MkCanonicalNF sv2 _) (MkNFLe p1 v1) (MkNFLe p2 v2) =
    case (leAntisym p1 p2, varsLeAntisym vs1 vs2 sv1 sv2 v1 v2) of
        (Refl, Refl) -> Refl

-- | Left injection for 'nfMax' under 'NFLe'.
nfMaxL :: foreach (a :: LevelNF) (b :: LevelNF) -> CanonicalNF a -> CanonicalNF b -> NFLe a (nfMax a b)
nfMaxL a@(MkLevelNF c1 vs1) b@(MkLevelNF c2 vs2) canA@(MkCanonicalNF sv1 alc1) (MkCanonicalNF sv2 alc2) =
    nfLeComplete
        a
        (nfMax a b)
        canA
        (MkCanonicalNF (mergeVarsSorted vs1 vs2 sv1 sv2) (mergeVarsAllLeConst c1 c2 vs1 vs2 alc1 alc2))
        ( \env -> case evalMergeVars env vs1 vs2 of
            Refl -> maxNatMono c1 (evalVars env vs1) (maxNat c1 c2) (maxNat (evalVars env vs1) (evalVars env vs2)) (leMaxL c1 c2) (leMaxL (evalVars env vs1) (evalVars env vs2))
        )

-- | Right injection for 'nfMax' under 'NFLe'.
nfMaxR :: foreach (a :: LevelNF) (b :: LevelNF) -> CanonicalNF a -> CanonicalNF b -> NFLe b (nfMax a b)
nfMaxR a@(MkLevelNF c1 vs1) b@(MkLevelNF c2 vs2) (MkCanonicalNF sv1 alc1) canB@(MkCanonicalNF sv2 alc2) =
    nfLeComplete
        b
        (nfMax a b)
        canB
        (MkCanonicalNF (mergeVarsSorted vs1 vs2 sv1 sv2) (mergeVarsAllLeConst c1 c2 vs1 vs2 alc1 alc2))
        ( \env -> case evalMergeVars env vs1 vs2 of
            Refl -> maxNatMono c2 (evalVars env vs2) (maxNat c1 c2) (maxNat (evalVars env vs1) (evalVars env vs2)) (leMaxR c1 c2) (leMaxR (evalVars env vs1) (evalVars env vs2))
        )

-- | Least upper bound for 'nfMax' under 'NFLe'.
nfMaxLub ::
    foreach (a :: LevelNF) (b :: LevelNF) (c :: LevelNF) ->
    CanonicalNF a ->
    CanonicalNF b ->
    CanonicalNF c ->
    NFLe a c ->
    NFLe b c ->
    NFLe (nfMax a b) c
nfMaxLub a@(MkLevelNF c1 vs1) b@(MkLevelNF c2 vs2) c (MkCanonicalNF sv1 alc1) (MkCanonicalNF sv2 alc2) canC ac bc =
    nfLeComplete
        (nfMax a b)
        c
        (MkCanonicalNF (mergeVarsSorted vs1 vs2 sv1 sv2) (mergeVarsAllLeConst c1 c2 vs1 vs2 alc1 alc2))
        canC
        ( \env -> case evalMergeVars env vs1 vs2 of
            Refl ->
                leMaxLub
                    (maxNat c1 c2)
                    (maxNat (evalVars env vs1) (evalVars env vs2))
                    (leMaxLub c1 c2 (leTrans (leMaxL c1 (evalVars env vs1)) (nfLeSound env a c ac)) (leTrans (leMaxL c2 (evalVars env vs2)) (nfLeSound env b c bc)))
                    (leMaxLub (evalVars env vs1) (evalVars env vs2) (leTrans (leMaxR c1 (evalVars env vs1)) (nfLeSound env a c ac)) (leTrans (leMaxR c2 (evalVars env vs2)) (nfLeSound env b c bc)))
        )

-- | Monotonicity of 'nfUp' under 'NFLe'.
nfUpMono :: foreach (a :: LevelNF) (b :: LevelNF) -> CanonicalNF a -> CanonicalNF b -> NFLe a b -> NFLe (nfUp a) (nfUp b)
nfUpMono a@(MkLevelNF c1 vs1) b@(MkLevelNF c2 vs2) (MkCanonicalNF sv1 alc1) (MkCanonicalNF sv2 alc2) ab =
    nfLeComplete
        (nfUp a)
        (nfUp b)
        (MkCanonicalNF (nfUpSorted vs1 sv1) (nfUpAllLeConst vs1 alc1))
        (MkCanonicalNF (nfUpSorted vs2 sv2) (nfUpAllLeConst vs2 alc2))
        ( \env -> case (evalNFUpVars env c1 vs1, evalNFUpVars env c2 vs2) of
            (Refl, Refl) -> LESucc (nfLeSound env a b ab)
        )

-- | Cancellation of 'nfUp' under 'NFLe'.
nfUpCancel :: foreach (a :: LevelNF) (b :: LevelNF) -> CanonicalNF a -> CanonicalNF b -> NFLe (nfUp a) (nfUp b) -> NFLe a b
nfUpCancel a@(MkLevelNF c1 vs1) b@(MkLevelNF c2 vs2) canA canB upAB =
    nfLeComplete
        a
        b
        canA
        canB
        ( \env -> case (evalNFUpVars env c1 vs1, evalNFUpVars env c2 vs2) of
            (Refl, Refl) -> case nfLeSound env (nfUp a) (nfUp b) upAB of
                LESucc p -> p
        )

-- | Decide 'VarBoundIn' on any 'VarOff' list.
data DecVarBound v c vs where
    DecVBYes :: VarBoundIn v c vs -> DecVarBound v c vs
    DecVBNo :: (VarBoundIn v c vs -> Void) -> DecVarBound v c vs

decVarBound :: foreach (v :: Nat) (c :: Nat) (vs :: [VarOff]) -> DecVarBound v c vs
decVarBound _ _ [] = DecVBNo (\vb -> case vb of {})
decVarBound v c (MkVarOff w d : rest) = case cmpNat v w of
    NatEQ Refl -> case decLE c d of
        DecLEYes p -> DecVBYes (VBHere p)
        DecLENo noP -> case decVarBound v c rest of
            DecVBYes vb -> DecVBYes (VBThere vb)
            DecVBNo noRest -> DecVBNo (\vb -> case vb of VBHere p -> noP p; VBThere r -> noRest r)
    NatLT lt -> case decVarBound v c rest of
        DecVBYes vb -> DecVBYes (VBThere vb)
        DecVBNo noRest -> DecVBNo (\vb -> case vb of VBHere _ -> ltIrrefl lt; VBThere r -> noRest r)
    NatGT gt -> case decVarBound v c rest of
        DecVBYes vb -> DecVBYes (VBThere vb)
        DecVBNo noRest -> DecVBNo (\vb -> case vb of VBHere _ -> ltIrrefl gt; VBThere r -> noRest r)

-- | Decide 'VarsLe'.
data DecVarsLe xs ys where
    DecVLYes :: VarsLe xs ys -> DecVarsLe xs ys
    DecVLNo :: (VarsLe xs ys -> Void) -> DecVarsLe xs ys

decVarsLe :: foreach (xs :: [VarOff]) (ys :: [VarOff]) -> DecVarsLe xs ys
decVarsLe [] _ = DecVLYes VLNil
decVarsLe (MkVarOff v c : rest) ys = case decVarBound v c ys of
    DecVBNo noVB -> DecVLNo (\(VLCons vb _) -> noVB vb)
    DecVBYes vb -> case decVarsLe rest ys of
        DecVLNo noRest -> DecVLNo (\(VLCons _ r) -> noRest r)
        DecVLYes vlRest -> DecVLYes (VLCons vb vlRest)

-- | Decidable 'NFLe' result.
type DecNFLe :: LevelNF -> LevelNF -> Type
data DecNFLe a b where
    DecNFLeYes :: NFLe a b -> DecNFLe a b
    DecNFLeNo :: (NFLe a b -> Void) -> DecNFLe a b

-- | Constructive decision procedure for 'NFLe'.
decNFLe :: foreach (a :: LevelNF) (b :: LevelNF) -> DecNFLe a b
decNFLe (MkLevelNF c1 vs1) (MkLevelNF c2 vs2) = case decLE c1 c2 of
    DecLENo noC -> DecNFLeNo (\(MkNFLe p _) -> noC p)
    DecLEYes p -> case decVarsLe vs1 vs2 of
        DecVLNo noV -> DecNFLeNo (\(MkNFLe _ v) -> noV v)
        DecVLYes vl -> DecNFLeYes (MkNFLe p vl)

-- | Helper: build @LevelExpr@ @LUp^k e@.
lUpN :: Nat -> LevelExpr -> LevelExpr
lUpN Zero e = e
lUpN (Succ k) e = LUp (lUpN k e)

-- | Reify a variable list back into a 'LevelExpr'.
reifyVars :: [VarOff] -> LevelExpr
reifyVars [] = L0
reifyVars (MkVarOff v c : rest) = LMax (lUpN c (LVar v)) (reifyVars rest)

-- | Reify a 'LevelNF' back into a 'LevelExpr'.
reifyNF :: LevelNF -> LevelExpr
reifyNF (MkLevelNF c0 vs) = LMax (lUpN c0 L0) (reifyVars vs)

-- | @u <= LUp^k u@.
llUpN :: foreach (k :: Nat) (u :: LevelExpr) -> LevelLe u (lUpN k u)
llUpN Zero _ = LLRefl
llUpN (Succ k) u = LLTrans (lUpN k u) (llUpN k u) LLUp

-- | Monotonicity of 'lUpN' in both the offset and the base expression.
llUpNMono :: foreach (k1 :: Nat) (k2 :: Nat) (u :: LevelExpr) (v :: LevelExpr) -> LE k1 k2 -> LevelLe u v -> LevelLe (lUpN k1 u) (lUpN k2 v)
llUpNMono Zero k2 _ v LEZero p = LLTrans v p (llUpN k2 v)
llUpNMono (Succ k1) (Succ k2) u v (LESucc q) p = LLUpMono (llUpNMono k1 k2 u v q p)

-- | Syntactic 'LevelLe' witnessing @LMax (LUp u) (LUp v) <= LUp (LMax u v)@.
llMaxUpToUpMax :: LevelLe (LMax (LUp u) (LUp v)) (LUp (LMax u v))
llMaxUpToUpMax = LLMaxLub (LLUpMono LLMaxL) (LLUpMono LLMaxR)

-- | Syntactic 'LevelLe' from a 'VarBoundIn' witness.
varBoundToLevelLe :: foreach (v :: Nat) (c :: Nat) (vs :: [VarOff]) -> VarBoundIn v c vs -> LevelLe (lUpN c (LVar v)) (reifyVars vs)
varBoundToLevelLe v c (MkVarOff _ d : _) (VBHere p) =
    LLTrans (lUpN d (LVar v)) (llUpNMono c d (LVar v) (LVar v) p LLRefl) LLMaxL
varBoundToLevelLe v c (MkVarOff _ _ : rest) (VBThere vb) =
    LLTrans (reifyVars rest) (varBoundToLevelLe v c rest vb) LLMaxR

-- | Syntactic 'LevelLe' from a 'VarsLe' witness.
varsLeToLevelLe :: foreach (xs :: [VarOff]) (ys :: [VarOff]) -> VarsLe xs ys -> LevelLe (reifyVars xs) (reifyVars ys)
varsLeToLevelLe [] _ VLNil = LLZero
varsLeToLevelLe (MkVarOff v c : rest) ys (VLCons vb restVL) =
    LLMaxLub (varBoundToLevelLe v c ys vb) (varsLeToLevelLe rest ys restVL)

-- | Syntactic 'LevelLe' between reified 'LevelNF's from 'NFLe'.
nfLeToReifiedLevelLe :: foreach (a :: LevelNF) (b :: LevelNF) -> NFLe a b -> LevelLe (reifyNF a) (reifyNF b)
nfLeToReifiedLevelLe (MkLevelNF c1 vs1) (MkLevelNF c2 vs2) (MkNFLe p vl) =
    LLMaxLub
        (LLTrans (lUpN c2 L0) (llUpNMono c1 c2 L0 L0 p LLRefl) LLMaxL)
        (LLTrans (reifyVars vs2) (varsLeToLevelLe vs1 vs2 vl) LLMaxR)

-- | Syntactic equivalence @reifyVars (nfUpVars vs) <= LUp (reifyVars vs)@.
reifyUpVarsLe :: foreach (vs :: [VarOff]) -> LevelLe (reifyVars (nfUpVars vs)) (LUp (reifyVars vs))
reifyUpVarsLe [] = LLZero
reifyUpVarsLe (MkVarOff _ _ : rest) =
    LLMaxLub
        (LLUpMono LLMaxL)
        (LLTrans (LUp (reifyVars rest)) (reifyUpVarsLe rest) (LLUpMono LLMaxR))

-- | Syntactic equivalence @LUp (reifyNF nf) <= reifyNF (nfUp nf)@ for saturated @nf@.
reifyUpBwd :: foreach (c0 :: Nat) (vs :: [VarOff]) -> AllLeConst c0 vs -> LevelLe (LUp (reifyNF (MkLevelNF c0 vs))) (reifyNF (nfUp (MkLevelNF c0 vs)))
reifyUpBwd c0 vs alc =
    LLTrans
        (LMax (LUp (lUpN c0 L0)) (LUp (reifyVars vs)))
        LLUpMaxDist
        (LLMaxLub LLMaxL (go vs alc))
  where
    go :: foreach (xs :: [VarOff]) -> AllLeConst c0 xs -> LevelLe (LUp (reifyVars xs)) (reifyNF (MkLevelNF (Succ c0) (nfUpVars xs)))
    go [] ALCNil = LLTrans (LUp (lUpN c0 L0)) (LLUpMono (llUpN c0 L0)) LLMaxL
    go (MkVarOff v c : rest) (ALCCons _ alcRest) =
        LLTrans
            (LMax (LUp (lUpN c (LVar v))) (LUp (reifyVars rest)))
            LLUpMaxDist
            ( LLMaxLub
                (LLTrans (reifyVars (nfUpVars (MkVarOff v c : rest))) LLMaxL LLMaxR)
                ( LLTrans
                    (reifyNF (MkLevelNF (Succ c0) (nfUpVars rest)))
                    (go rest alcRest)
                    (LLMaxLub LLMaxL (LLTrans (reifyVars (nfUpVars (MkVarOff v c : rest))) LLMaxR LLMaxR))
                )
            )

-- | Syntactic equivalence @reifyNF (nfUp nf) <= LUp (reifyNF nf)@.
reifyUpFwd :: foreach (nf :: LevelNF) -> LevelLe (reifyNF (nfUp nf)) (LUp (reifyNF nf))
reifyUpFwd (MkLevelNF _ vs) =
    LLMaxLub
        (LLUpMono LLMaxL)
        (LLTrans (LUp (reifyVars vs)) (reifyUpVarsLe vs) (LLUpMono LLMaxR))

-- | Syntactic equivalence @reifyVars (insertVar v c ys) <= LMax (lUpN c (LVar v)) (reifyVars ys)@.
reifyInsertFwd :: foreach (v :: Nat) (c :: Nat) (ys :: [VarOff]) -> LevelLe (reifyVars (insertVar v c ys)) (LMax (lUpN c (LVar v)) (reifyVars ys))
reifyInsertFwd _ _ [] = LLRefl
reifyInsertFwd v c (MkVarOff w d : rest) = case cmpNat v w of
    NatLT vLtW -> case cmpNatOrdLT vLtW of
        Refl -> LLRefl
    NatEQ Refl -> case cmpNatOrdEQ v of
        Refl ->
            let hd :: LevelLe (lUpN (maxNat c d) (LVar v)) (LMax (lUpN c (LVar v)) (reifyVars (MkVarOff v d : rest)))
                hd = case decLE c d of
                    DecLEYes p -> case leAntisym (leMaxLub c d p (leRefl d)) (leMaxR c d) of
                        Refl -> LLTrans (reifyVars (MkVarOff v d : rest)) LLMaxL LLMaxR
                    DecLENo noP -> case leAntisym (leMaxLub c d (leRefl c) (notLeToGe c d noP)) (leMaxL c d) of
                        Refl -> LLMaxL
             in LLMaxLub hd (LLTrans (reifyVars (MkVarOff v d : rest)) LLMaxR LLMaxR)
    NatGT wLtV -> case cmpNatOrdGT wLtV of
        Refl ->
            LLMaxLub
                (LLTrans (reifyVars (MkVarOff w d : rest)) LLMaxL LLMaxR)
                ( LLTrans
                    (LMax (lUpN c (LVar v)) (reifyVars rest))
                    (reifyInsertFwd v c rest)
                    (LLMaxLub LLMaxL (LLTrans (reifyVars (MkVarOff w d : rest)) LLMaxR LLMaxR))
                )

-- | Reverse syntactic equivalence @LMax (lUpN c (LVar v)) (reifyVars ys) <= reifyVars (insertVar v c ys)@.
reifyInsertBwd :: foreach (v :: Nat) (c :: Nat) (ys :: [VarOff]) -> LevelLe (LMax (lUpN c (LVar v)) (reifyVars ys)) (reifyVars (insertVar v c ys))
reifyInsertBwd _ _ [] = LLRefl
reifyInsertBwd v c (MkVarOff w d : rest) = case cmpNat v w of
    NatLT vLtW -> case cmpNatOrdLT vLtW of
        Refl -> LLRefl
    NatEQ Refl -> case cmpNatOrdEQ v of
        Refl ->
            LLMaxLub
                (LLTrans (lUpN (maxNat c d) (LVar v)) (llUpNMono c (maxNat c d) (LVar v) (LVar v) (leMaxL c d) LLRefl) LLMaxL)
                ( LLMaxLub
                    (LLTrans (lUpN (maxNat c d) (LVar v)) (llUpNMono d (maxNat c d) (LVar v) (LVar v) (leMaxR c d) LLRefl) LLMaxL)
                    LLMaxR
                )
    NatGT wLtV -> case cmpNatOrdGT wLtV of
        Refl ->
            LLMaxLub
                (LLTrans (reifyVars (insertVar v c rest)) (LLTrans (LMax (lUpN c (LVar v)) (reifyVars rest)) LLMaxL (reifyInsertBwd v c rest)) LLMaxR)
                ( LLMaxLub
                    LLMaxL
                    (LLTrans (reifyVars (insertVar v c rest)) (LLTrans (LMax (lUpN c (LVar v)) (reifyVars rest)) LLMaxR (reifyInsertBwd v c rest)) LLMaxR)
                )

-- | Syntactic equivalence @reifyVars (mergeVars xs ys) <= LMax (reifyVars xs) (reifyVars ys)@.
reifyMergeFwd :: foreach (xs :: [VarOff]) (ys :: [VarOff]) -> LevelLe (reifyVars (mergeVars xs ys)) (LMax (reifyVars xs) (reifyVars ys))
reifyMergeFwd [] _ = LLMaxR
reifyMergeFwd (MkVarOff v c : xs) ys =
    LLTrans
        (LMax (lUpN c (LVar v)) (reifyVars (mergeVars xs ys)))
        (reifyInsertFwd v c (mergeVars xs ys))
        ( LLMaxLub
            (LLTrans (reifyVars (MkVarOff v c : xs)) LLMaxL LLMaxL)
            ( LLTrans
                (LMax (reifyVars xs) (reifyVars ys))
                (reifyMergeFwd xs ys)
                (LLMaxLub (LLTrans (reifyVars (MkVarOff v c : xs)) LLMaxR LLMaxL) LLMaxR)
            )
        )

-- | Reverse syntactic equivalence @LMax (reifyVars xs) (reifyVars ys) <= reifyVars (mergeVars xs ys)@.
reifyMergeBwd :: foreach (xs :: [VarOff]) (ys :: [VarOff]) -> LevelLe (LMax (reifyVars xs) (reifyVars ys)) (reifyVars (mergeVars xs ys))
reifyMergeBwd [] _ = LLMaxLub LLZero LLRefl
reifyMergeBwd (MkVarOff v c : xs) ys =
    LLTrans
        (LMax (lUpN c (LVar v)) (reifyVars (mergeVars xs ys)))
        ( LLMaxLub
            ( LLMaxLub
                LLMaxL
                (LLTrans (reifyVars (mergeVars xs ys)) (LLTrans (LMax (reifyVars xs) (reifyVars ys)) LLMaxL (reifyMergeBwd xs ys)) LLMaxR)
            )
            (LLTrans (reifyVars (mergeVars xs ys)) (LLTrans (LMax (reifyVars xs) (reifyVars ys)) LLMaxR (reifyMergeBwd xs ys)) LLMaxR)
        )
        (reifyInsertBwd v c (mergeVars xs ys))

-- | Syntactic equivalence @u <= reifyNF (normLevel u)@ and @reifyNF (normLevel u) <= u@.
normLevelEquivLe :: foreach (u :: LevelExpr) -> (LevelLe u (reifyNF (normLevel u)), LevelLe (reifyNF (normLevel u)) u)
normLevelEquivLe L0 = (LLZero, LLMaxLub LLRefl LLRefl)
normLevelEquivLe (LVar v) = (LLTrans (reifyVars [MkVarOff v Zero]) LLMaxL LLMaxR, LLMaxLub LLZero (LLMaxLub LLRefl LLZero))
normLevelEquivLe (LUp u) = case inspect normLevel u of
    Reveal nf Refl -> case nf of
        MkLevelNF c0 vs -> case (normLevelEquivLe u, normLevelCanonical u) of
            ((fwdU, bwdU), MkCanonicalNF _ alcU) ->
                ( LLTrans (LUp (reifyNF nf)) (LLUpMono fwdU) (reifyUpBwd c0 vs alcU)
                , LLTrans (LUp (reifyNF nf)) (reifyUpFwd nf) (LLUpMono bwdU)
                )
normLevelEquivLe (LMax u v) = case inspect normLevel u of
    Reveal nf1 Refl -> case inspect normLevel v of
        Reveal nf2 Refl -> case nf1 of
            MkLevelNF c1 vs1 -> case nf2 of
                MkLevelNF c2 vs2 ->
                    case (normLevelEquivLe u, normLevelEquivLe v) of
                        ((fwdU, bwdU), (fwdV, bwdV)) ->
                            let fwdC1 = LLTrans (lUpN (maxNat c1 c2) L0) (llUpNMono c1 (maxNat c1 c2) L0 L0 (leMaxL c1 c2) LLRefl) LLMaxL
                                fwdC2 = LLTrans (lUpN (maxNat c1 c2) L0) (llUpNMono c2 (maxNat c1 c2) L0 L0 (leMaxR c1 c2) LLRefl) LLMaxL
                                fwd =
                                    LLMaxLub
                                        (LLTrans (reifyNF nf1) fwdU (LLMaxLub fwdC1 (LLTrans (reifyVars (mergeVars vs1 vs2)) (LLTrans (LMax (reifyVars vs1) (reifyVars vs2)) LLMaxL (reifyMergeBwd vs1 vs2)) LLMaxR)))
                                        (LLTrans (reifyNF nf2) fwdV (LLMaxLub fwdC2 (LLTrans (reifyVars (mergeVars vs1 vs2)) (LLTrans (LMax (reifyVars vs1) (reifyVars vs2)) LLMaxR (reifyMergeBwd vs1 vs2)) LLMaxR)))
                                bwdC :: LevelLe (lUpN (maxNat c1 c2) L0) (LMax u v)
                                bwdC = case decLE c1 c2 of
                                    DecLEYes p -> case leAntisym (leMaxLub c1 c2 p (leRefl c2)) (leMaxR c1 c2) of
                                        Refl -> LLTrans v (LLTrans (reifyNF nf2) LLMaxL bwdV) LLMaxR
                                    DecLENo noP -> case leAntisym (leMaxLub c1 c2 (leRefl c1) (notLeToGe c1 c2 noP)) (leMaxL c1 c2) of
                                        Refl -> LLTrans u (LLTrans (reifyNF nf1) LLMaxL bwdU) LLMaxL
                                bwd =
                                    LLMaxLub
                                        bwdC
                                        ( LLTrans
                                            (LMax (reifyVars vs1) (reifyVars vs2))
                                            (reifyMergeFwd vs1 vs2)
                                            (LLMaxLub (LLTrans u (LLTrans (reifyNF nf1) LLMaxR bwdU) LLMaxL) (LLTrans v (LLTrans (reifyNF nf2) LLMaxR bwdV) LLMaxR))
                                        )
                             in (fwd, bwd)

-- | Completeness of syntactic 'LevelLe' via 'NFLe': @NFLe (normLevel u) (normLevel v) -> LevelLe u v@.
nfLeToLevelLe :: foreach (u :: LevelExpr) (v :: LevelExpr) -> NFLe (normLevel u) (normLevel v) -> LevelLe u v
nfLeToLevelLe u v nfLe = case (normLevelEquivLe u, normLevelEquivLe v) of
    ((fwdU, _), (_, bwdV)) ->
        LLTrans
            (reifyNF (normLevel u))
            fwdU
            (LLTrans (reifyNF (normLevel v)) (nfLeToReifiedLevelLe (normLevel u) (normLevel v) nfLe) bwdV)

-- | Completeness: universal semantic entailment implies canonical 'NFLe'.
levelLeCompleteNF :: foreach (u :: LevelExpr) (v :: LevelExpr) -> SemLevelLe u v -> NFLe (normLevel u) (normLevel v)
levelLeCompleteNF u v sem =
    nfLeComplete
        (normLevel u)
        (normLevel v)
        (normLevelCanonical u)
        (normLevelCanonical v)
        ( \env -> case (evalNormLevel env u, evalNormLevel env v) of
            (Refl, Refl) -> sem env
        )

-- | Decidable entailment result for 'LevelExpr'.
type DecLevelLe :: LevelExpr -> LevelExpr -> Type
data DecLevelLe u v where
    DecLevelLeYes :: LevelLe u v -> SemLevelLe u v -> DecLevelLe u v
    DecLevelLeNo :: (SemLevelLe u v -> Void) -> (LevelLe u v -> Void) -> DecLevelLe u v

-- | Proof-producing decision procedure for universe-level entailment @u <= v@.
decLevelLe :: foreach (u :: LevelExpr) (v :: LevelExpr) -> DecLevelLe u v
decLevelLe u v = case decNFLe (normLevel u) (normLevel v) of
    DecNFLeYes nfP ->
        let synP = nfLeToLevelLe u v nfP
         in DecLevelLeYes synP (levelLeSound u v synP)
    DecNFLeNo noNF ->
        let noSem :: SemLevelLe u v -> Void
            noSem sem = noNF (levelLeCompleteNF u v sem)
         in DecLevelLeNo noSem (\synP -> noSem (levelLeSound u v synP))

-- | Decidable equivalence result for 'LevelExpr' via canonical 'LevelNF'.
type DecLevelEq :: LevelExpr -> LevelExpr -> Type
data DecLevelEq u v where
    DecLevelEqYes :: normLevel u :~: normLevel v -> LevelLe u v -> LevelLe v u -> DecLevelEq u v
    DecLevelEqNo :: (normLevel u :~: normLevel v -> Void) -> DecLevelEq u v

-- | Proof-producing decision procedure for ACUI universe-level equality.
decLevelEq :: foreach (u :: LevelExpr) (v :: LevelExpr) -> DecLevelEq u v
decLevelEq u v = case (decNFLe (normLevel u) (normLevel v), decNFLe (normLevel v) (normLevel u)) of
    (DecNFLeYes uv, DecNFLeYes vu) ->
        DecLevelEqYes
            (nfLeAntisym (normLevel u) (normLevel v) (normLevelCanonical u) (normLevelCanonical v) uv vu)
            (nfLeToLevelLe u v uv)
            (nfLeToLevelLe v u vu)
    (DecNFLeNo noUV, _) ->
        DecLevelEqNo (\Refl -> noUV (nfLeRefl (normLevel u)))
    (_, DecNFLeNo noVU) ->
        DecLevelEqNo (\Refl -> noVU (nfLeRefl (normLevel u)))

-- | ACUI Law 1: @LMax u u === u@.
normMaxIdem :: foreach (u :: LevelExpr) -> normLevel (LMax u u) :~: normLevel u
normMaxIdem u =
    nfLeAntisym
        (normLevel (LMax u u))
        (normLevel u)
        (normLevelCanonical (LMax u u))
        (normLevelCanonical u)
        (levelLeCompleteNF (LMax u u) u (levelLeSound (LMax u u) u (LLMaxLub LLRefl LLRefl)))
        (levelLeCompleteNF u (LMax u u) (levelLeSound u (LMax u u) LLMaxL))

-- | ACUI Law 2: @LMax u v === LMax v u@.
normMaxComm :: foreach (u :: LevelExpr) (v :: LevelExpr) -> normLevel (LMax u v) :~: normLevel (LMax v u)
normMaxComm u v =
    nfLeAntisym
        (normLevel (LMax u v))
        (normLevel (LMax v u))
        (normLevelCanonical (LMax u v))
        (normLevelCanonical (LMax v u))
        (levelLeCompleteNF (LMax u v) (LMax v u) (levelLeSound (LMax u v) (LMax v u) (LLMaxLub LLMaxR LLMaxL)))
        (levelLeCompleteNF (LMax v u) (LMax u v) (levelLeSound (LMax v u) (LMax u v) (LLMaxLub LLMaxR LLMaxL)))

-- | ACUI Law 3: @LMax (LMax u v) w === LMax u (LMax v w)@.
normMaxAssoc :: foreach (u :: LevelExpr) (v :: LevelExpr) (w :: LevelExpr) -> normLevel (LMax (LMax u v) w) :~: normLevel (LMax u (LMax v w))
normMaxAssoc u v w =
    nfLeAntisym
        (normLevel (LMax (LMax u v) w))
        (normLevel (LMax u (LMax v w)))
        (normLevelCanonical (LMax (LMax u v) w))
        (normLevelCanonical (LMax u (LMax v w)))
        ( levelLeCompleteNF
            (LMax (LMax u v) w)
            (LMax u (LMax v w))
            (levelLeSound (LMax (LMax u v) w) (LMax u (LMax v w)) (LLMaxLub (LLMaxLub LLMaxL (LLTrans (LMax v w) LLMaxL LLMaxR)) (LLTrans (LMax v w) LLMaxR LLMaxR)))
        )
        ( levelLeCompleteNF
            (LMax u (LMax v w))
            (LMax (LMax u v) w)
            (levelLeSound (LMax u (LMax v w)) (LMax (LMax u v) w) (LLMaxLub (LLTrans (LMax u v) LLMaxL LLMaxL) (LLMaxLub (LLTrans (LMax u v) LLMaxR LLMaxL) LLMaxR)))
        )

-- | ACUI Law 4: @LMax L0 u === u@.
normMaxZeroL :: foreach (u :: LevelExpr) -> normLevel (LMax L0 u) :~: normLevel u
normMaxZeroL u =
    nfLeAntisym
        (normLevel (LMax L0 u))
        (normLevel u)
        (normLevelCanonical (LMax L0 u))
        (normLevelCanonical u)
        (levelLeCompleteNF (LMax L0 u) u (levelLeSound (LMax L0 u) u (LLMaxLub LLZero LLRefl)))
        (levelLeCompleteNF u (LMax L0 u) (levelLeSound u (LMax L0 u) LLMaxR))

-- | ACUI Law 5: @LMax (LUp u) (LUp v) === LUp (LMax u v)@.
normMaxUpDist :: foreach (u :: LevelExpr) (v :: LevelExpr) -> normLevel (LMax (LUp u) (LUp v)) :~: normLevel (LUp (LMax u v))
normMaxUpDist u v =
    nfLeAntisym
        (normLevel (LMax (LUp u) (LUp v)))
        (normLevel (LUp (LMax u v)))
        (normLevelCanonical (LMax (LUp u) (LUp v)))
        (normLevelCanonical (LUp (LMax u v)))
        (levelLeCompleteNF (LMax (LUp u) (LUp v)) (LUp (LMax u v)) (levelLeSound (LMax (LUp u) (LUp v)) (LUp (LMax u v)) llMaxUpToUpMax))
        (levelLeCompleteNF (LUp (LMax u v)) (LMax (LUp u) (LUp v)) (levelLeSound (LUp (LMax u v)) (LMax (LUp u) (LUp v)) LLUpMaxDist))

-- | ACUI Law 6: @LMax u (LUp u) === LUp u@.
normMaxAbsorbUp :: foreach (u :: LevelExpr) -> normLevel (LMax u (LUp u)) :~: normLevel (LUp u)
normMaxAbsorbUp u =
    nfLeAntisym
        (normLevel (LMax u (LUp u)))
        (normLevel (LUp u))
        (normLevelCanonical (LMax u (LUp u)))
        (normLevelCanonical (LUp u))
        (levelLeCompleteNF (LMax u (LUp u)) (LUp u) (levelLeSound (LMax u (LUp u)) (LUp u) (LLMaxLub LLUp LLRefl)))
        (levelLeCompleteNF (LUp u) (LMax u (LUp u)) (levelLeSound (LUp u) (LMax u (LUp u)) LLMaxR))

-- ---------------------------------------------------------------------------
-- 4. Stratified Tarski universe, ULift, and Hook-Howe strong Sigma boundary
-- ---------------------------------------------------------------------------

{- | Stratified Tarski universe codes indexed by 'LevelExpr', mirroring the
formation rules of @-XStratifiedTypes@ (@U u :: U (LUp u)@, @Prop :: U L0@,
@ULift :: U u -> U (LMax u v)@, @Pi@ and strong @Sigma@ at @LMax u v@).
-}
type StratCode :: LevelExpr -> Type
data StratCode u where
    SCUnit :: StratCode L0
    SCEmpty :: StratCode L0
    SCBool :: StratCode L0
    SCNat :: StratCode L0
    SCProp :: StratCode L0
    SCUniv :: foreach (u :: LevelExpr) -> StratCode (LUp u)
    SCULift :: foreach (u :: LevelExpr) (v :: LevelExpr) -> StratCode u -> StratCode (LMax u v)
    SCPi :: StratCode u -> StratCode v -> StratCode (LMax u v)
    SCSigma :: StratCode u -> StratCode v -> StratCode (LMax u v)
    SCProd :: StratCode u -> StratCode v -> StratCode (LMax u v)
    SCSum :: StratCode u -> StratCode v -> StratCode (LMax u v)

-- | Zero-cost explicit lifting box @ULift@ preserving payload representation.
type ULiftBox :: Type -> Type
data ULiftBox a where
    MkULiftBox :: {unULiftBox :: a} -> ULiftBox a

-- | Disjoint sum for decoding 'SCSum'.
type StratSum :: Type -> Type -> Type
data StratSum a b where
    SInl :: a -> StratSum a b
    SInr :: b -> StratSum a b

-- | Semantic truth value for decoding impredicative @Prop :: U L0@.
data StratPropVal
    = SPFalse
    | SPTrue
    deriving (Eq, Show)

-- | Structural Tarski decoding of 'StratCode' into host types.
type ElStrat :: forall {u :: LevelExpr}. StratCode u -> Type
type family ElStrat c where
    ElStrat SCUnit = ()
    ElStrat SCEmpty = Void
    ElStrat SCBool = Bool
    ElStrat SCNat = Nat
    ElStrat SCProp = StratPropVal
    ElStrat (SCUniv u) = StratCode u
    ElStrat (SCULift _ _ a) = ULiftBox (ElStrat a)
    ElStrat (SCPi a b) = ElStrat a -> ElStrat b
    ElStrat (SCSigma a b) = (ElStrat a, ElStrat b)
    ElStrat (SCProd a b) = (ElStrat a, ElStrat b)
    ElStrat (SCSum a b) = StratSum (ElStrat a) (ElStrat b)

-- | Wrap an element into 'ULiftBox'.
uliftIsoTo :: a -> ULiftBox a
uliftIsoTo = MkULiftBox

-- | Unwrap an element from 'ULiftBox'.
uliftIsoFrom :: ULiftBox a -> a
uliftIsoFrom (MkULiftBox x) = x

-- | Lifting from @L0@ to @u@ normalizes directly to @u@ (@LMax L0 u === u@).
uliftZeroLevelEq :: foreach (u :: LevelExpr) -> normLevel (LMax L0 u) :~: normLevel u
uliftZeroLevelEq = normMaxZeroL

{- | Hook-Howe strong @Sigma@ bound (Hook and Howe 1986): strong
@Sigma (a :: U u) (B a)@ inhabits @LMax (LUp u) v@, which is strictly at
least @LUp u@.
-}
hookHoweStrongSigmaLifted :: LevelLe (LUp u) (LMax (LUp u) v)
hookHoweStrongSigmaLifted = LLMaxL

-- | Hook-Howe negative theorem: strong @Sigma (a :: U u) (B a)@ can NEVER inhabit @U u@.
noHookHoweSigmaInSameUniv :: foreach (u :: LevelExpr) (v :: LevelExpr) -> LevelLe (LMax (LUp u) v) u -> Void
noHookHoweSigmaInSameUniv u v p = levelLeNotUpSelf u (LLTrans (LMax (LUp u) v) LLMaxL p)

{- | Universe-polymorphic @Category u v@ lives in @U (LMax (LUp u) (LUp v))@
because @obj :: U u@ lives in @U (LUp u)@ and @hom :: obj -> obj -> U v@ lives
in @U (LMax u (LUp v))@.
-}
categoryCode :: foreach (u :: LevelExpr) (v :: LevelExpr) -> StratCode (LMax (LUp u) (LUp v))
categoryCode u v = SCSigma (SCUniv u) (SCUniv v)

-- | @HaskCat \@u = Category (LUp u) u@ lives at @LMax (LUp (LUp u)) (LUp u)@.
haskCatCode :: foreach (u :: LevelExpr) -> StratCode (LMax (LUp (LUp u)) (LUp u))
haskCatCode u = categoryCode (LUp u) u

-- | The canonical level of @HaskCat \@u@ normalizes to @LUp (LUp u)@.
haskCatLevelEq :: foreach (u :: LevelExpr) -> normLevel (LMax (LUp (LUp u)) (LUp u)) :~: normLevel (LUp (LUp u))
haskCatLevelEq u =
    case normMaxComm (LUp (LUp u)) (LUp u) of
        Refl -> normMaxAbsorbUp (LUp u)

{- | Canonical @Prop@ tripos over @HaskCat \@u@ lifts @Prop :: U L0@ into
@U (LMax L0 u)@ via 'SCULift'.
-}
propTriposCode :: foreach (u :: LevelExpr) -> StratCode (LMax (LMax L0 u) (LUp u))
propTriposCode u = SCProd (SCULift L0 u SCProp) (SCUniv u)

-- | The level of 'propTriposCode' normalizes directly to @LUp u@.
propTriposLevelEq :: foreach (u :: LevelExpr) -> normLevel (LMax (LMax L0 u) (LUp u)) :~: normLevel (LUp u)
propTriposLevelEq u =
    nfLeAntisym
        (normLevel (LMax (LMax L0 u) (LUp u)))
        (normLevel (LUp u))
        (normLevelCanonical (LMax (LMax L0 u) (LUp u)))
        (normLevelCanonical (LUp u))
        (levelLeCompleteNF (LMax (LMax L0 u) (LUp u)) (LUp u) (levelLeSound (LMax (LMax L0 u) (LUp u)) (LUp u) (LLMaxLub (LLMaxLub LLZero LLUp) LLRefl)))
        (levelLeCompleteNF (LUp u) (LMax (LMax L0 u) (LUp u)) (levelLeSound (LUp u) (LMax (LMax L0 u) (LUp u)) LLMaxR))

-- ---------------------------------------------------------------------------
-- 5. ModeP to ModeL stratification boundary guard
-- ---------------------------------------------------------------------------

{- | Descriptor of a @ModeP@ datatype crossing the @ModeP -> ModeL@ boundary
(small predicative types vs impredicative @Type :: Type@ types).
-}
data ModePCode
    = MPUnit
    | MPBool
    | MPNat
    | MPProd ModePCode ModePCode
    | MPSum ModePCode ModePCode
    | MPArr ModePCode ModePCode
    | MPDyn
    | MPPolyBox
    | MPHurkens
    deriving (Eq, Show)

-- | Inductive certificate that a @ModeP@ datatype is predicatively stratified at @u@.
type StratifiedAt :: ModePCode -> LevelExpr -> Type
data StratifiedAt c u where
    SAUnit :: StratifiedAt MPUnit L0
    SABool :: StratifiedAt MPBool L0
    SANat :: StratifiedAt MPNat L0
    SAProd :: StratifiedAt a u -> StratifiedAt b v -> StratifiedAt (MPProd a b) (LMax u v)
    SASum :: StratifiedAt a u -> StratifiedAt b v -> StratifiedAt (MPSum a b) (LMax u v)
    SAArr :: StratifiedAt a u -> StratifiedAt b v -> StratifiedAt (MPArr a b) (LMax u v)

-- | Existential pair packaging an inferred universe level and 'StratifiedAt' witness.
type SomeStratified :: ModePCode -> Type
data SomeStratified c where
    MkSomeStratified :: foreach (u :: LevelExpr) -> StratifiedAt c u -> SomeStratified c

-- | Promote any boundary-certified @ModeP@ datatype into a stratified @ModeL@ 'StratCode'.
promoteModeP :: StratifiedAt c u -> StratCode u
promoteModeP SAUnit = SCUnit
promoteModeP SABool = SCBool
promoteModeP SANat = SCNat
promoteModeP (SAProd sa sb) = SCProd (promoteModeP sa) (promoteModeP sb)
promoteModeP (SASum sa sb) = SCSum (promoteModeP sa) (promoteModeP sb)
promoteModeP (SAArr sa sb) = SCPi (promoteModeP sa) (promoteModeP sb)

-- | Automated @ModeP -> ModeL@ boundary guard rejecting impredicative @Type :: Type@ crossings.
checkModePBoundary :: foreach (c :: ModePCode) -> Maybe (SomeStratified c)
checkModePBoundary MPUnit = Just (MkSomeStratified L0 SAUnit)
checkModePBoundary MPBool = Just (MkSomeStratified L0 SABool)
checkModePBoundary MPNat = Just (MkSomeStratified L0 SANat)
checkModePBoundary (MPProd a b) = case (checkModePBoundary a, checkModePBoundary b) of
    (Just (MkSomeStratified u sa), Just (MkSomeStratified v sb)) ->
        Just (MkSomeStratified (LMax u v) (SAProd sa sb))
    _ -> Nothing
checkModePBoundary (MPSum a b) = case (checkModePBoundary a, checkModePBoundary b) of
    (Just (MkSomeStratified u sa), Just (MkSomeStratified v sb)) ->
        Just (MkSomeStratified (LMax u v) (SASum sa sb))
    _ -> Nothing
checkModePBoundary (MPArr a b) = case (checkModePBoundary a, checkModePBoundary b) of
    (Just (MkSomeStratified u sa), Just (MkSomeStratified v sb)) ->
        Just (MkSomeStratified (LMax u v) (SAArr sa sb))
    _ -> Nothing
checkModePBoundary MPDyn = Nothing
checkModePBoundary MPPolyBox = Nothing
checkModePBoundary MPHurkens = Nothing

-- | Negative theorem: @data Dyn = forall (a :: Type). MkDyn a@ can never cross into @U u@.
noDynCrossing :: StratifiedAt MPDyn u -> Void
noDynCrossing sa = case sa of {}

-- | Negative theorem: @data PolyBox = MkPolyBox (forall (a :: Type). a -> a)@ can never cross into @U u@.
noPolyBoxCrossing :: StratifiedAt MPPolyBox u -> Void
noPolyBoxCrossing sa = case sa of {}

-- | Negative theorem: Hurkens' impredicative self-encoding can never cross into @U u@.
noHurkensCrossing :: StratifiedAt MPHurkens u -> Void
noHurkensCrossing sa = case sa of {}

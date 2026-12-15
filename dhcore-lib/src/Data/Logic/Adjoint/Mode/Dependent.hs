{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Intuitionistic adjoint mode theories @(M, >=, sigma)@, context independence
('CtxGe'), structural permission propagation ('CtxHasRule'), and verified
concrete mode theories for linear/non-linear logic ('lnlModeTheory'),
affine/linear logic ('affineModeTheory'), lax logic ('laxModeTheory'), and
call-by-push-value ('cbpvModeTheory').

See Note [Intuitionistic Adjoint Mode Theories].
-}
module Data.Logic.Adjoint.Mode.Dependent (
    -- * Structural rules and permission sets
    StructRule (..),
    StructPerm (..),
    permNone,
    permWeak,
    permContr,
    permBoth,
    InPerm (..),
    PermSub (..),
    permSubRefl,
    permSubTrans,

    -- * Adjoint mode theories
    ModeTheory (..),
    mtPermSub,

    -- * Context permutations, independence, and structural permissions
    ModeAnn (..),
    Perm (..),
    permSym,
    permAppendL,
    permAppendR,
    CtxGe (..),
    ctxGeTrans,
    ctxGeAppend,
    SplitCtxGe (..),
    ctxGeSplit,
    permCtxGe,
    CtxHasRule (..),
    ctxHasRuleFromGe,
    ctxHasRuleAppend,
    SplitCtxHasRule (..),
    ctxHasRuleSplit,
    permCtxHasRule,

    -- * Linear/Non-Linear (LNL) mode theory
    LNLMode (..),
    LNLGe (..),
    LNLHasRule (..),
    lnlPerm,
    lnlModeTheory,
    lnlNotLGeU,
    lnlLinearNoWeak,
    lnlLinearNoContr,

    -- * Affine/Linear/Unrestricted mode theory
    AffMode (..),
    AffGe (..),
    AffHasRule (..),
    affinePerm,
    affineModeTheory,
    affNotAGeU,
    affNotLGeA,
    affNotLGeU,
    affNoContr,
    affLinearNoWeak,
    affLinearNoContr,

    -- * Lax logic mode theory
    LaxMode (..),
    LaxGe (..),
    LaxHasRule (..),
    laxPerm,
    laxModeTheory,
    laxNotXGeT,

    -- * Call-By-Push-Value (CBPV) mode theory
    CBPVMode (..),
    CBPVGe (..),
    CBPVHasRule (..),
    cbpvPerm,
    cbpvModeTheory,
    cbpvNotCGeV,
    cbpvCompNoWeak,
    cbpvCompNoContr,
) where

import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.Void (Void)
import Prelude (Bool (..), Eq, Show)

{- Note [Intuitionistic Adjoint Mode Theories]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An intuitionistic adjoint mode theory is a triple @(M, >=, sigma)@ where:

  * @M@ is a set of modes of truth;
  * @(>=)@ is a preorder on @M@ (reflexive and transitive);
  * @sigma : M -> P({W, C})@ assigns to each mode @m@ its set of admissible
    structural rules among weakening ('SRWeak') and contraction ('SRContr'),
    subject to monotonicity: if @m >= k@ then @sigma(k) <= sigma(m)@.

The preorder encodes the declaration of independence: a derivation of a
proposition @A_k@ at mode @k@ may depend only on antecedents @B_m@ with
@m >= k@ ('CtxGe'). Monotonicity ensures that structural rules available at
mode @k@ remain available on every antecedent of a valid derivation at mode
@k@ ('ctxHasRuleFromGe'), which is necessary for cut elimination.

Primary published sources:

  * Jason Reed (2009), "A Judgmental Deconstruction of Modal Logic",
    CMU manuscript (https://www.cs.cmu.edu/~jcreed/papers/jdml.pdf),
    Sections 2, 3, and 4.4 (mode preorder, independence invariant, and
    substructural monotonicity).
  * Klaas Pruiksma, William Chargin, Frank Pfenning, and Jason Reed (2018),
    "Adjoint Logic", CMU manuscript
    (https://www.cs.cmu.edu/~fp/papers/adjoint18b.pdf),
    Section 2, Definition 1, Example 2, and Section 3.2 (Examples 10, 11, 13,
    and 15).
  * Frank Pfenning (2023), "Lecture Notes on Adjoint Logic", CMU 15-836
    Lecture 11 (https://www.cs.cmu.edu/~fp/courses/15836-f23/lectures/11-adjoint.pdf),
    Sections 2 and 5.
  * Junyoung Jang, Sophia Roshal, Frank Pfenning, and Brigitte Pientka (2024),
    "Adjoint Natural Deduction", FSCD 2024 (arXiv:2402.01428), Section 2.

Concrete mode theories formalized here:

  * 'lnlModeTheory': Nick Benton (1995), "A Mixed Linear and Non-Linear
    Logic: Proofs, Terms and Models", CSL 1994, Springer LNCS 933, pp. 121-135;
    Neelakantan R. Krishnaswami, Cecilia Pradic, and Nick Benton (2015),
    "Integrating Dependent and Linear Types", POPL 2015, ACM, pp. 17-30,
    Section 2 (@U >= L@, @sigma(U) = {W, C}@, @sigma(L) = {}@).
  * 'affineModeTheory': Pruiksma et al. (2018), Section 1; Pfenning (2023),
    Section 1; Jang et al. (2024), Section 1 (@U >= A >= L@,
    @sigma(U) = {W, C}@, @sigma(A) = {W}@, @sigma(L) = {}@).
  * 'laxModeTheory': Matt Fairtlough and Michael Mendler (1997),
    "Propositional Lax Logic", Information and Computation 137(1):1-33;
    Frank Pfenning and Rowan Davies (2001), "A Judgmental Reconstruction of
    Modal Logic", MSCS 11(4):511-540; Pruiksma et al. (2018), Example 15
    (@T >= X@, @sigma(T) = sigma(X) = {W, C}@).
  * 'cbpvModeTheory': Paul Blain Levy (2001), "Call-By-Push-Value", PhD
    thesis, Queen Mary, University of London; Pierre-Marie Pedrot and Nicolas
    Tabareau (2020), "The Fire Triangle: How to Mix Substitution, Dependent
    Elimination, and Effects", POPL 2020, PACMPL 4, Article 58 (hal-02383109),
    Sections 2.5 and 3 (@V >= C@, pure values with @sigma(V) = {W, C}@ and
    linear/effectful computations with @sigma(C) = {}@).
-}

-- ---------------------------------------------------------------------------
-- 1. Structural rules and permission sets
-- ---------------------------------------------------------------------------

-- | Structural rules controlled by a mode: weakening (@W@) and contraction (@C@).
data StructRule
    = SRWeak
    | SRContr
    deriving (Eq, Show)

-- | Explicit finite subset of @{W, C}@.
data StructPerm = MkStructPerm
    { spWeak :: Bool
    , spContr :: Bool
    }
    deriving (Eq, Show)

-- | Empty structural permission set @{}@ (linear mode).
permNone :: StructPerm
permNone = MkStructPerm False False

-- | Weakening-only permission set @{W}@ (affine mode).
permWeak :: StructPerm
permWeak = MkStructPerm True False

-- | Contraction-only permission set @{C}@ (strict or relevant mode).
permContr :: StructPerm
permContr = MkStructPerm False True

-- | Full structural permission set @{W, C}@ (unrestricted mode).
permBoth :: StructPerm
permBoth = MkStructPerm True True

-- | Witness that a structural rule belongs to a concrete 'StructPerm'.
type InPerm :: StructRule -> StructPerm -> Type
data InPerm r p where
    InPermWeak :: InPerm SRWeak (MkStructPerm True c)
    InPermContr :: InPerm SRContr (MkStructPerm w True)

-- | Inclusion of structural permission sets: @sigma(k) <= sigma(m)@.
type PermSub ::
    forall {mode :: Type}.
    (StructRule -> mode -> Type) ->
    mode ->
    mode ->
    Type
data PermSub hasRule k m where
    MkPermSub ::
        { runPermSub :: forall (r :: StructRule). hasRule r k -> hasRule r m
        } ->
        PermSub hasRule k m

-- | Reflexivity of structural permission inclusion.
permSubRefl ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {m :: mode}.
    PermSub hasRule m m
permSubRefl = MkPermSub (\h -> h)

-- | Transitivity of structural permission inclusion.
permSubTrans ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {k :: mode} {m :: mode} {n :: mode}.
    PermSub hasRule k m ->
    PermSub hasRule m n ->
    PermSub hasRule k n
permSubTrans (MkPermSub f) (MkPermSub g) = MkPermSub (\h -> g (f h))

-- ---------------------------------------------------------------------------
-- 2. Adjoint mode theories
-- ---------------------------------------------------------------------------

-- | Witness bundle for an intuitionistic adjoint mode theory @(mode, ge, hasRule)@.
type ModeTheory ::
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    Type
data ModeTheory mode ge hasRule where
    MkModeTheory ::
        forall (mode :: Type) (ge :: mode -> mode -> Type) (hasRule :: StructRule -> mode -> Type).
        { mtRefl :: forall {m :: mode}. ge m m
        , mtTrans :: forall {m :: mode} {k :: mode} {r :: mode}. ge m k -> ge k r -> ge m r
        , mtMono :: forall {m :: mode} {k :: mode} {s :: StructRule}. ge m k -> hasRule s k -> hasRule s m
        } ->
        ModeTheory mode ge hasRule

-- | Package monotonicity of a mode theory as a 'PermSub' inclusion.
mtPermSub ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {k :: mode}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    PermSub hasRule k m
mtPermSub mt gmk = MkPermSub (mtMono mt gmk)

-- ---------------------------------------------------------------------------
-- 3. Context permutations, independence, and structural permissions
-- ---------------------------------------------------------------------------

-- | Proof-relevant permutation between two list contexts.
type Perm :: forall {a :: Type}. [a] -> [a] -> Type
data Perm xs ys where
    PermRefl :: Perm xs xs
    PermSwap :: Perm (x : y : xs) (y : x : xs)
    PermSkip :: Perm xs ys -> Perm (x : xs) (x : ys)
    PermTrans :: Perm xs ys -> Perm ys zs -> Perm xs zs

-- | Invert a context permutation.
permSym :: forall {a :: Type} {xs :: [a]} {ys :: [a]}. Perm xs ys -> Perm ys xs
permSym PermRefl = PermRefl
permSym PermSwap = PermSwap
permSym (PermSkip p) = PermSkip (permSym p)
permSym (PermTrans p q) = PermTrans (permSym q) (permSym p)

-- | Extend a permutation on the left of a list concatenation.
permAppendL ::
    forall {a :: Type} {xs :: [a]} {ys :: [a]} {zs :: [a]}.
    Perm xs ys ->
    Perm (xs ++ zs) (ys ++ zs)
permAppendL PermRefl = PermRefl
permAppendL PermSwap = PermSwap
permAppendL (PermSkip p) = PermSkip (permAppendL p)
permAppendL (PermTrans p q) = PermTrans (permAppendL p) (permAppendL q)

-- | Extend a permutation on the right of a list concatenation.
permAppendR ::
    forall {a :: Type} {xs :: [a]} {ys :: [a]}.
    foreach (zs :: [a]) ->
    Perm xs ys ->
    Perm (zs ++ xs) (zs ++ ys)
permAppendR [] p = p
permAppendR (_ : zs) p = PermSkip (permAppendR zs p)

-- | Mode-annotated context entry @A_m@ pairing a mode @m@ with payload @a@.
data ModeAnn mode a = MkModeAnn mode a
    deriving (Eq, Show)

{- | Context independence predicate: @CtxGe ge m gamma@ states that every
mode-annotated entry @MkModeAnn n x@ in @gamma@ satisfies @n >= m@.
-}
type CtxGe ::
    forall {mode :: Type} {a :: Type}.
    (mode -> mode -> Type) ->
    mode ->
    [ModeAnn mode a] ->
    Type
data CtxGe ge m gamma where
    CtxGeNil :: CtxGe ge m '[]
    CtxGeCons ::
        ge n m ->
        CtxGe ge m xs ->
        CtxGe ge m (MkModeAnn n x : xs)

-- | Lower the target mode of a context independence witness along @m >= k@.
ctxGeTrans ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {m :: mode} {k :: mode} {gamma :: [ModeAnn mode a]}.
    ModeTheory mode ge hasRule ->
    CtxGe ge m gamma ->
    ge m k ->
    CtxGe ge k gamma
ctxGeTrans _ CtxGeNil _ = CtxGeNil
ctxGeTrans mt (CtxGeCons gxm rest) gmk =
    CtxGeCons (mtTrans mt gxm gmk) (ctxGeTrans mt rest gmk)

-- | Combine context independence witnesses across list concatenation.
ctxGeAppend ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {a :: Type} {m :: mode} {g1 :: [ModeAnn mode a]} {g2 :: [ModeAnn mode a]}.
    CtxGe ge m g1 ->
    CtxGe ge m g2 ->
    CtxGe ge m (g1 ++ g2)
ctxGeAppend CtxGeNil g2 = g2
ctxGeAppend (CtxGeCons gxm rest) g2 = CtxGeCons gxm (ctxGeAppend rest g2)

-- | Pair of context independence witnesses obtained by splitting @g1 ++ g2@.
type SplitCtxGe ::
    forall {mode :: Type} {a :: Type}.
    (mode -> mode -> Type) ->
    mode ->
    [ModeAnn mode a] ->
    [ModeAnn mode a] ->
    Type
data SplitCtxGe ge m g1 g2 where
    MkSplitCtxGe ::
        CtxGe ge m g1 ->
        CtxGe ge m g2 ->
        SplitCtxGe ge m g1 g2

-- | Split a context independence witness over @g1 ++ g2@.
ctxGeSplit ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {a :: Type} {m :: mode} {g2 :: [ModeAnn mode a]}.
    foreach (g1 :: [ModeAnn mode a]) ->
    CtxGe ge m (g1 ++ g2) ->
    SplitCtxGe ge m g1 g2
ctxGeSplit [] g = MkSplitCtxGe CtxGeNil g
ctxGeSplit (MkModeAnn _ _ : xs) (CtxGeCons gx rest) =
    case ctxGeSplit xs rest of
        MkSplitCtxGe g1 g2 -> MkSplitCtxGe (CtxGeCons gx g1) g2

-- | Transport context independence along a permutation.
permCtxGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {a :: Type} {m :: mode} {xs :: [ModeAnn mode a]} {ys :: [ModeAnn mode a]}.
    Perm xs ys ->
    CtxGe ge m xs ->
    CtxGe ge m ys
permCtxGe PermRefl g = g
permCtxGe PermSwap (CtxGeCons gx (CtxGeCons gy rest)) = CtxGeCons gy (CtxGeCons gx rest)
permCtxGe (PermSkip p) (CtxGeCons gx rest) = CtxGeCons gx (permCtxGe p rest)
permCtxGe (PermTrans p q) g = permCtxGe q (permCtxGe p g)

{- | Structural permission predicate on a context (Pruiksma et al. 2018,
Definition 1): @CtxHasRule hasRule r gamma@ holds when every entry
@MkModeAnn n x@ in @gamma@ admits rule @r@ at mode @n@.
-}
type CtxHasRule ::
    forall {mode :: Type} {a :: Type}.
    (StructRule -> mode -> Type) ->
    StructRule ->
    [ModeAnn mode a] ->
    Type
data CtxHasRule hasRule r gamma where
    CtxHasRuleNil :: CtxHasRule hasRule r '[]
    CtxHasRuleCons ::
        hasRule r n ->
        CtxHasRule hasRule r xs ->
        CtxHasRule hasRule r (MkModeAnn n x : xs)

{- | Propagate a structural rule from a lower-bound mode @m@ to every entry of
an independent context @gamma >= m@ by monotonicity.
-}
ctxHasRuleFromGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {m :: mode} {r :: StructRule} {gamma :: [ModeAnn mode a]}.
    ModeTheory mode ge hasRule ->
    CtxGe ge m gamma ->
    hasRule r m ->
    CtxHasRule hasRule r gamma
ctxHasRuleFromGe _ CtxGeNil _ = CtxHasRuleNil
ctxHasRuleFromGe mt (CtxGeCons gxm rest) hr =
    CtxHasRuleCons (mtMono mt gxm hr) (ctxHasRuleFromGe mt rest hr)

-- | Combine context structural permission witnesses across list concatenation.
ctxHasRuleAppend ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {r :: StructRule} {g1 :: [ModeAnn mode a]} {g2 :: [ModeAnn mode a]}.
    CtxHasRule hasRule r g1 ->
    CtxHasRule hasRule r g2 ->
    CtxHasRule hasRule r (g1 ++ g2)
ctxHasRuleAppend CtxHasRuleNil g2 = g2
ctxHasRuleAppend (CtxHasRuleCons hx rest) g2 = CtxHasRuleCons hx (ctxHasRuleAppend rest g2)

-- | Pair of context structural permission witnesses obtained by splitting @g1 ++ g2@.
type SplitCtxHasRule ::
    forall {mode :: Type} {a :: Type}.
    (StructRule -> mode -> Type) ->
    StructRule ->
    [ModeAnn mode a] ->
    [ModeAnn mode a] ->
    Type
data SplitCtxHasRule hasRule r g1 g2 where
    MkSplitCtxHasRule ::
        CtxHasRule hasRule r g1 ->
        CtxHasRule hasRule r g2 ->
        SplitCtxHasRule hasRule r g1 g2

-- | Split a context structural permission witness over @g1 ++ g2@.
ctxHasRuleSplit ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {r :: StructRule} {g2 :: [ModeAnn mode a]}.
    foreach (g1 :: [ModeAnn mode a]) ->
    CtxHasRule hasRule r (g1 ++ g2) ->
    SplitCtxHasRule hasRule r g1 g2
ctxHasRuleSplit [] g = MkSplitCtxHasRule CtxHasRuleNil g
ctxHasRuleSplit (MkModeAnn _ _ : xs) (CtxHasRuleCons hx rest) =
    case ctxHasRuleSplit xs rest of
        MkSplitCtxHasRule g1 g2 -> MkSplitCtxHasRule (CtxHasRuleCons hx g1) g2

-- | Transport context structural permissions along a permutation.
permCtxHasRule ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {a :: Type} {r :: StructRule} {xs :: [ModeAnn mode a]} {ys :: [ModeAnn mode a]}.
    Perm xs ys ->
    CtxHasRule hasRule r xs ->
    CtxHasRule hasRule r ys
permCtxHasRule PermRefl g = g
permCtxHasRule PermSwap (CtxHasRuleCons hx (CtxHasRuleCons hy rest)) = CtxHasRuleCons hy (CtxHasRuleCons hx rest)
permCtxHasRule (PermSkip p) (CtxHasRuleCons hx rest) = CtxHasRuleCons hx (permCtxHasRule p rest)
permCtxHasRule (PermTrans p q) g = permCtxHasRule q (permCtxHasRule p g)

-- ---------------------------------------------------------------------------
-- 4. Linear/Non-Linear (LNL) mode theory
-- ---------------------------------------------------------------------------

-- | Modes of Benton's Linear/Non-Linear logic: unrestricted (@U@) and linear (@L@).
data LNLMode
    = ModeU
    | ModeL
    deriving (Eq, Show)

-- | Preorder on 'LNLMode': @ModeU >= ModeL@.
type LNLGe :: LNLMode -> LNLMode -> Type
data LNLGe m k where
    LNLGeRefl :: LNLGe m m
    LNLGeUL :: LNLGe ModeU ModeL

-- | Structural permissions of 'LNLMode': @sigma(ModeU) = {W, C}@, @sigma(ModeL) = {}@.
type LNLHasRule :: StructRule -> LNLMode -> Type
data LNLHasRule r m where
    LNLWeakU :: LNLHasRule SRWeak ModeU
    LNLContrU :: LNLHasRule SRContr ModeU

-- | Concrete permission set for each 'LNLMode'.
lnlPerm :: LNLMode -> StructPerm
lnlPerm ModeU = permBoth
lnlPerm ModeL = permNone

-- | Transitivity of 'LNLGe'.
lnlTrans :: forall {m :: LNLMode} {k :: LNLMode} {r :: LNLMode}. LNLGe m k -> LNLGe k r -> LNLGe m r
lnlTrans LNLGeRefl g = g
lnlTrans g LNLGeRefl = g

-- | Monotonicity of 'LNLHasRule' along 'LNLGe'.
lnlMono :: forall {m :: LNLMode} {k :: LNLMode} {s :: StructRule}. LNLGe m k -> LNLHasRule s k -> LNLHasRule s m
lnlMono LNLGeRefl h = h
lnlMono LNLGeUL h = case h of {}

-- | Verified Linear/Non-Linear adjoint mode theory (@U >= L@).
lnlModeTheory :: ModeTheory LNLMode LNLGe LNLHasRule
lnlModeTheory =
    MkModeTheory
        { mtRefl = LNLGeRefl
        , mtTrans = lnlTrans
        , mtMono = lnlMono
        }

-- | Strict separation witness: @ModeL@ is not greater than or equal to @ModeU@.
lnlNotLGeU :: LNLGe ModeL ModeU -> Void
lnlNotLGeU g = case g of {}

-- | Linear propositions do not admit weakening.
lnlLinearNoWeak :: LNLHasRule SRWeak ModeL -> Void
lnlLinearNoWeak h = case h of {}

-- | Linear propositions do not admit contraction.
lnlLinearNoContr :: LNLHasRule SRContr ModeL -> Void
lnlLinearNoContr h = case h of {}

-- ---------------------------------------------------------------------------
-- 5. Affine/Linear/Unrestricted mode theory
-- ---------------------------------------------------------------------------

-- | Modes of the three-point substructural chain: unrestricted (@U@), affine (@A@), linear (@L@).
data AffMode
    = AffU
    | AffA
    | AffL
    deriving (Eq, Show)

-- | Preorder on 'AffMode': @AffU >= AffA >= AffL@.
type AffGe :: AffMode -> AffMode -> Type
data AffGe m k where
    AffGeRefl :: AffGe m m
    AffGeUA :: AffGe AffU AffA
    AffGeAL :: AffGe AffA AffL
    AffGeUL :: AffGe AffU AffL

-- | Structural permissions of 'AffMode': @sigma(U) = {W, C}@, @sigma(A) = {W}@, @sigma(L) = {}@.
type AffHasRule :: StructRule -> AffMode -> Type
data AffHasRule r m where
    AffWeakU :: AffHasRule SRWeak AffU
    AffContrU :: AffHasRule SRContr AffU
    AffWeakA :: AffHasRule SRWeak AffA

-- | Concrete permission set for each 'AffMode'.
affinePerm :: AffMode -> StructPerm
affinePerm AffU = permBoth
affinePerm AffA = permWeak
affinePerm AffL = permNone

-- | Transitivity of 'AffGe'.
affTrans :: forall {m :: AffMode} {k :: AffMode} {r :: AffMode}. AffGe m k -> AffGe k r -> AffGe m r
affTrans AffGeRefl g = g
affTrans g AffGeRefl = g
affTrans AffGeUA AffGeAL = AffGeUL

-- | Monotonicity of 'AffHasRule' along 'AffGe'.
affMono :: forall {m :: AffMode} {k :: AffMode} {s :: StructRule}. AffGe m k -> AffHasRule s k -> AffHasRule s m
affMono AffGeRefl h = h
affMono AffGeUA AffWeakA = AffWeakU
affMono AffGeAL h = case h of {}
affMono AffGeUL h = case h of {}

-- | Verified affine/linear/unrestricted adjoint mode theory (@U >= A >= L@).
affineModeTheory :: ModeTheory AffMode AffGe AffHasRule
affineModeTheory =
    MkModeTheory
        { mtRefl = AffGeRefl
        , mtTrans = affTrans
        , mtMono = affMono
        }

-- | Strict separation witness: @AffA@ is not greater than or equal to @AffU@.
affNotAGeU :: AffGe AffA AffU -> Void
affNotAGeU g = case g of {}

-- | Strict separation witness: @AffL@ is not greater than or equal to @AffA@.
affNotLGeA :: AffGe AffL AffA -> Void
affNotLGeA g = case g of {}

-- | Strict separation witness: @AffL@ is not greater than or equal to @AffU@.
affNotLGeU :: AffGe AffL AffU -> Void
affNotLGeU g = case g of {}

-- | Affine propositions do not admit contraction.
affNoContr :: AffHasRule SRContr AffA -> Void
affNoContr h = case h of {}

-- | Linear propositions in 'AffMode' do not admit weakening.
affLinearNoWeak :: AffHasRule SRWeak AffL -> Void
affLinearNoWeak h = case h of {}

-- | Linear propositions in 'AffMode' do not admit contraction.
affLinearNoContr :: AffHasRule SRContr AffL -> Void
affLinearNoContr h = case h of {}

-- ---------------------------------------------------------------------------
-- 6. Lax logic mode theory
-- ---------------------------------------------------------------------------

-- | Modes of Fairtlough-Mendler / Pfenning-Davies lax logic: truth (@T@) and lax truth (@X@).
data LaxMode
    = LaxT
    | LaxX
    deriving (Eq, Show)

-- | Preorder on 'LaxMode': @LaxT >= LaxX@.
type LaxGe :: LaxMode -> LaxMode -> Type
data LaxGe m k where
    LaxGeRefl :: LaxGe m m
    LaxGeTX :: LaxGe LaxT LaxX

-- | Structural permissions of 'LaxMode': @sigma(LaxT) = sigma(LaxX) = {W, C}@.
type LaxHasRule :: StructRule -> LaxMode -> Type
data LaxHasRule r m where
    LaxHasRuleAll :: LaxHasRule r m

-- | Concrete permission set for each 'LaxMode'.
laxPerm :: LaxMode -> StructPerm
laxPerm LaxT = permBoth
laxPerm LaxX = permBoth

-- | Transitivity of 'LaxGe'.
laxTrans :: forall {m :: LaxMode} {k :: LaxMode} {r :: LaxMode}. LaxGe m k -> LaxGe k r -> LaxGe m r
laxTrans LaxGeRefl g = g
laxTrans g LaxGeRefl = g

-- | Monotonicity of 'LaxHasRule' along 'LaxGe'.
laxMono :: forall {m :: LaxMode} {k :: LaxMode} {s :: StructRule}. LaxGe m k -> LaxHasRule s k -> LaxHasRule s m
laxMono _ _ = LaxHasRuleAll

-- | Verified lax logic adjoint mode theory (@T >= X@).
laxModeTheory :: ModeTheory LaxMode LaxGe LaxHasRule
laxModeTheory =
    MkModeTheory
        { mtRefl = LaxGeRefl
        , mtTrans = laxTrans
        , mtMono = laxMono
        }

-- | Strict separation witness: lax truth @LaxX@ is not greater than or equal to truth @LaxT@.
laxNotXGeT :: LaxGe LaxX LaxT -> Void
laxNotXGeT g = case g of {}

-- ---------------------------------------------------------------------------
-- 7. Call-By-Push-Value (CBPV) mode theory
-- ---------------------------------------------------------------------------

-- | Modes of Call-By-Push-Value: pure values (@V@) and effectful computations (@C@).
data CBPVMode
    = ModeV
    | ModeC
    deriving (Eq, Show)

-- | Preorder on 'CBPVMode': pure values @ModeV >= ModeC@ effectful computations.
type CBPVGe :: CBPVMode -> CBPVMode -> Type
data CBPVGe m k where
    CBPVGeRefl :: CBPVGe m m
    CBPVGeVC :: CBPVGe ModeV ModeC

-- | Structural permissions of 'CBPVMode': @sigma(ModeV) = {W, C}@, @sigma(ModeC) = {}@.
type CBPVHasRule :: StructRule -> CBPVMode -> Type
data CBPVHasRule r m where
    CBPVWeakV :: CBPVHasRule SRWeak ModeV
    CBPVContrV :: CBPVHasRule SRContr ModeV

-- | Concrete permission set for each 'CBPVMode'.
cbpvPerm :: CBPVMode -> StructPerm
cbpvPerm ModeV = permBoth
cbpvPerm ModeC = permNone

-- | Transitivity of 'CBPVGe'.
cbpvTrans :: forall {m :: CBPVMode} {k :: CBPVMode} {r :: CBPVMode}. CBPVGe m k -> CBPVGe k r -> CBPVGe m r
cbpvTrans CBPVGeRefl g = g
cbpvTrans g CBPVGeRefl = g

-- | Monotonicity of 'CBPVHasRule' along 'CBPVGe'.
cbpvMono :: forall {m :: CBPVMode} {k :: CBPVMode} {s :: StructRule}. CBPVGe m k -> CBPVHasRule s k -> CBPVHasRule s m
cbpvMono CBPVGeRefl h = h
cbpvMono CBPVGeVC h = case h of {}

-- | Verified Call-By-Push-Value adjoint mode theory (@V >= C@).
cbpvModeTheory :: ModeTheory CBPVMode CBPVGe CBPVHasRule
cbpvModeTheory =
    MkModeTheory
        { mtRefl = CBPVGeRefl
        , mtTrans = cbpvTrans
        , mtMono = cbpvMono
        }

-- | Strict separation witness: computations @ModeC@ cannot satisfy @ModeC >= ModeV@.
cbpvNotCGeV :: CBPVGe ModeC ModeV -> Void
cbpvNotCGeV g = case g of {}

-- | Raw effectful computations do not admit unrestricted weakening.
cbpvCompNoWeak :: CBPVHasRule SRWeak ModeC -> Void
cbpvCompNoWeak h = case h of {}

-- | Raw effectful computations do not admit unrestricted contraction.
cbpvCompNoContr :: CBPVHasRule SRContr ModeC -> Void
cbpvCompNoContr h = case h of {}

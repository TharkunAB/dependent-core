{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Intuitionistic adjoint logic sequent calculus @ADJ^E@ ('Deriv'),
independence preservation ('derivIndependence'), compound identity expansion
('idExpand'), shift adjunction ('shiftUnit', 'shiftCounit', 'shiftAdjRight',
'shiftAdjLeft'), cut-free shift invertibility ('invertUpR', 'invertDownL'),
multicut admissibility and cut elimination ('multicutAdmissible',
'cutAdmissible', 'cutElim'), derived linear exponential ('bangF') in
'lnlModeTheory', and derived lax monad ('laxF') in 'laxModeTheory'.

See Note [Adjoint Shifts and Derived Modalities] and
Note [Multicut Admissibility for Adjoint Logic].
-}
module Data.Logic.Adjoint.Sequent.Dependent (
    -- * Mode-indexed formulas and well-formedness
    Form (..),
    formMode (..),
    WfForm (..),
    wfFormMode,

    -- * Sequent calculus derivations and independence
    CutFlag (..),
    Deriv (..),
    derivIndependence,
    lnlIndependenceBlocksLinearUp,

    -- * Context structural helpers
    ctxWeaken,
    ctxContract,

    -- * Identity expansion (Pruiksma et al. 2018, Theorem 5)
    idExpand,

    -- * Shift invertibility and adjunction
    invertUpR,
    UnboxDown (..),
    invertDownL,
    invertDownLHead,
    shiftUnit,
    shiftCounit,
    shiftAdjRight,
    shiftAdjLeft,

    -- * Multicut admissibility and cut elimination (Pruiksma et al. 2018, Theorems 3 and 4)
    DelCopies (..),
    MultiContr (..),
    multicutAdmissible,
    cutAdmissible,
    cutElim,

    -- * Derived linear exponential in LNL mode theory
    bangF (..),
    wfBang,
    mapUp (..),
    mapBang (..),
    bangDereliction,
    bangCounit,
    bangWeak,
    bangContr,
    bangDigging,
    bangDeletion,
    bangDuplication,
    bangPromotion,

    -- * Derived lax monad in lax mode theory
    laxF (..),
    wfLax,
    laxReturn,
    laxFmap,
    laxJoin,
    laxStrength,
    laxBind,
) where

import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.Logic.Adjoint.Mode.Dependent (
    CtxGe (..),
    CtxHasRule (..),
    LNLGe (..),
    LNLHasRule (..),
    LNLMode (..),
    LaxGe (..),
    LaxHasRule (..),
    LaxMode (..),
    ModeAnn (..),
    ModeTheory (..),
    Perm (..),
    StructRule (..),
    ctxGeAppend,
    ctxGeTrans,
    ctxHasRuleFromGe,
    laxModeTheory,
    lnlModeTheory,
    lnlNotLGeU,
    permAppendL,
    permCtxGe,
    permSym,
 )
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)
import Prelude (Eq, Show)

{- Note [Adjoint Shifts and Derived Modalities]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Intuitionistic adjoint logic combines multiple substructural logics in a single
sequent calculus parameterized by a mode theory @(M, >=, sigma)@. Every
proposition has an intrinsic mode of truth ('formMode'), and sequent entries
pair each proposition explicitly with its mode ('MkModeAnn' @m A@), matching
the judgmental notation @A_m@ of Pruiksma et al. (2018) and Pfenning (2023).
Logical connectives (@1@, @*@, @-@, @&@, @+@, @Top@, @0@) act uniformly within
a single mode, while two primitive shift connectives move propositions across
modes when @m >= k@:

  * 'FUp' @m k A_k@ (written @up^m_k A_k@): a negative proposition at mode @m@
    built from @A@ at mode @k@. Its right rule is invertible ('invertUpR') and
    preserves independence because @Gamma >= m@ and @m >= k@ yield @Gamma >= k@.
  * 'FDown' @m k A_m@ (written @down^m_k A_m@): a positive proposition at mode
    @k@ built from @A@ at mode @m@. Its left rule is invertible ('invertDownL')
    and preserves independence because @m >= k@ and @k >= r@ yield @m >= r@.

The shifts form an adjunction @FDown m k -| FUp m k@ between mode @m@ and mode
@k@ ('shiftUnit', 'shiftCounit', 'shiftAdjRight', 'shiftAdjLeft'). Composing
the shifts in the two directions yields the standard modal operators:

  * In 'lnlModeTheory' (@ModeU >= ModeL@, @sigma(U) = {W, C}@, @sigma(L) = {}@),
    the comonad @Bang A = FDown ModeU ModeL (FUp ModeU ModeL A)@ recovers
    Girard's linear exponential @!A@ with derived dereliction, weakening,
    contraction, digging, deletion, duplication, and promotion.
  * In 'laxModeTheory' (@LaxT >= LaxX@, @sigma(T) = sigma(X) = {W, C}@), the
    monad @Lax A = FUp LaxT LaxX (FDown LaxT LaxX A)@ recovers the strong monad
    of Fairtlough-Mendler and Pfenning-Davies lax logic.

Primary published sources:

  * Nick Benton (1995), "A Mixed Linear and Non-Linear Logic: Proofs, Terms
    and Models", CSL 1994, Springer LNCS 933, pp. 121-135 (LNL adjunction
    @F -| G@ decomposing @! = F . G@).
  * Jason Reed (2009), "A Judgmental Deconstruction of Modal Logic", CMU
    manuscript (https://www.cs.cmu.edu/~jcreed/papers/jdml.pdf), Sections 2-4
    (adjoint shifts @F@, @U@, Theorems 4.1-4.3).
  * Daniel R. Licata and Michael Shulman (2016), "Adjoint Logic with a
    2-Category of Modes", LFCS 2016, Springer LNCS 9537, pp. 219-235,
    Sections 2-4 (Theorem 1, Lemma 1); Daniel R. Licata, Michael Shulman,
    and Mitchell Riley (2017), "A Fibrational Framework for Substructural and
    Modal Logics", FSCD 2017, LIPIcs 84, pp. 25:1-25:22, Sections 2, 3.8,
    3.11, 4 (Theorems 4.4 and 4.6, Lemma 4.5, Corollary 4.8), and 6
    (Theorems 6.6-6.8).
  * Klaas Pruiksma, William Chargin, Frank Pfenning, and Jason Reed (2018),
    "Adjoint Logic", CMU manuscript
    (https://www.cs.cmu.edu/~fp/papers/adjoint18b.pdf), Section 2 (system
    @ADJ^E@, Figure 1, Example 2, Theorems 3-5) and Section 3.2 (Examples 10,
    11, and 15, Theorems 12 and 16).
  * Frank Pfenning (2023), "Lecture Notes on Adjoint Logic", CMU 15-836
    Lecture 11 (https://www.cs.cmu.edu/~fp/courses/15836-f23/lectures/11-adjoint.pdf),
    Sections 2-5 and Figure 1.
  * Junyoung Jang, Sophia Roshal, Frank Pfenning, and Brigitte Pientka (2024),
    "Adjoint Natural Deduction", FSCD 2024 (arXiv:2402.01428), Section 2
    (Theorems 1-2, Examples 4 and 9).
-}

{- Note [Multicut Admissibility for Adjoint Logic]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Explicit contraction ('DContr') prevents direct structural cut elimination on a
single cut occurrence. Following Gentzen (1935) and Pruiksma et al. (2018,
Section 2.4, Theorems 3 and 4), 'multicutAdmissible' removes @n >= 1@ copies of
the cut formula @A_m@ simultaneously, tracked by a deletion mask 'DelCopies'
and a contraction witness 'MultiContr' (requiring @SRContr@ in @sigma(m)@
whenever @n >= 2@).

Termination is certified by three nested single-argument structural recursions
matching the lexicographic triple @(WfForm A_m, D1, D2)@:

  1. Outer recursion on 'WfForm' @A_m@ reduces principal cuts to subformulas.
  2. Middle recursion on @D1@ commutes every left rule in @D1@ past @D2@.
  3. Inner recursion on @D2@ commutes every non-principal rule in @D2@, handles
     weakening and contraction of cut copies, and eliminates residual copies in
     principal cuts before invoking the outer recursion.

Every recursive call passes a strict structural subterm at its recursion level,
and every datatype in the module is strictly positive, so GHC's totality
checker verifies 'multicutAdmissible', 'cutAdmissible', and 'cutElim' as 100%
total at both @-O0@ and @-O2@.
-}

-- ---------------------------------------------------------------------------
-- 1. Mode-indexed formulas and well-formedness
-- ---------------------------------------------------------------------------

-- | Propositions of intuitionistic adjoint logic, each tagged with its mode(s).
data Form mode atom
    = FAtom mode atom
    | FOne mode
    | FTensor mode (Form mode atom) (Form mode atom)
    | FLolli mode (Form mode atom) (Form mode atom)
    | FWith mode (Form mode atom) (Form mode atom)
    | FPlus mode (Form mode atom) (Form mode atom)
    | FTop mode
    | FZero mode
    | -- | Upshift @up^m_k A_k@: intrinsic mode @m@, requires @m >= k@ and @formMode A = k@.
      FUp mode mode (Form mode atom)
    | -- | Downshift @down^m_k A_m@: intrinsic mode @k@, requires @m >= k@ and @formMode A = m@.
      FDown mode mode (Form mode atom)
    deriving (Eq, Show)

-- | Intrinsic mode of a proposition.
formMode :: forall {mode :: Type} {atom :: Type}. Form mode atom -> mode
formMode (FAtom m _) = m
formMode (FOne m) = m
formMode (FTensor m _ _) = m
formMode (FLolli m _ _) = m
formMode (FWith m _ _) = m
formMode (FPlus m _ _) = m
formMode (FTop m) = m
formMode (FZero m) = m
formMode (FUp m _ _) = m
formMode (FDown _ k _) = k

{- | Well-formedness of a proposition @a@ at mode @m@: every connective matches
the mode of its subformulas and every shift carries a proof of @m >= k@.
-}
type WfForm ::
    forall {mode :: Type} {atom :: Type}.
    (mode -> mode -> Type) ->
    Form mode atom ->
    mode ->
    Type
data WfForm ge a m where
    WfAtom :: WfForm ge (FAtom m p) m
    WfOne :: WfForm ge (FOne m) m
    WfTensor :: WfForm ge a m -> WfForm ge b m -> WfForm ge (FTensor m a b) m
    WfLolli :: WfForm ge a m -> WfForm ge b m -> WfForm ge (FLolli m a b) m
    WfWith :: WfForm ge a m -> WfForm ge b m -> WfForm ge (FWith m a b) m
    WfPlus :: WfForm ge a m -> WfForm ge b m -> WfForm ge (FPlus m a b) m
    WfTop :: WfForm ge (FTop m) m
    WfZero :: WfForm ge (FZero m) m
    WfUp :: ge m k -> WfForm ge a k -> WfForm ge (FUp m k a) m
    WfDown :: ge m k -> WfForm ge a m -> WfForm ge (FDown m k a) k

-- | A well-formed proposition at mode @m@ has intrinsic mode @m@.
wfFormMode ::
    forall {mode :: Type} {atom :: Type} {ge :: mode -> mode -> Type} {a :: Form mode atom} {m :: mode}.
    WfForm ge a m ->
    formMode a :~: m
wfFormMode WfAtom = Refl
wfFormMode WfOne = Refl
wfFormMode (WfTensor _ _) = Refl
wfFormMode (WfLolli _ _) = Refl
wfFormMode (WfWith _ _) = Refl
wfFormMode (WfPlus _ _) = Refl
wfFormMode WfTop = Refl
wfFormMode WfZero = Refl
wfFormMode (WfUp _ _) = Refl
wfFormMode (WfDown _ _) = Refl

-- ---------------------------------------------------------------------------
-- 2. Sequent calculus derivations (ADJ^E) and independence
-- ---------------------------------------------------------------------------

-- | Flag distinguishing cut-free derivations ('CutFree') from derivations with 'DCut' ('WithCut').
data CutFlag
    = CutFree
    | WithCut
    deriving (Eq, Show)

{- | Sequent calculus derivations @gamma |- c@ of intuitionistic adjoint logic
with explicit exchange, weakening, and contraction (@ADJ^E@, Pruiksma et al.
2018, Figure 1; Pfenning 2023, Figure 1). Context entries and conclusions pair
each formula with its mode via 'ModeAnn'. Identity ('DId') is restricted to
atomic propositions so that 'idExpand' establishes Theorem 5 constructively.
-}
type Deriv ::
    CutFlag ->
    forall (mode :: Type) ->
    (mode -> mode -> Type) ->
    (StructRule -> mode -> Type) ->
    forall (atom :: Type) ->
    [ModeAnn mode (Form mode atom)] ->
    ModeAnn mode (Form mode atom) ->
    Type
data Deriv cf mode ge hasRule atom gamma c where
    -- | Atomic identity: @P_m |- P_m@.
    DId :: Deriv cf mode ge hasRule atom '[MkModeAnn m (FAtom m p)] (MkModeAnn m (FAtom m p))
    -- | Explicit context exchange.
    DExch ::
        Perm g1 g2 ->
        Deriv cf mode ge hasRule atom g2 c ->
        Deriv cf mode ge hasRule atom g1 c
    -- | Explicit weakening gated by @SRWeak in sigma(ma)@ and independence @ma >= mc@.
    DWeak ::
        hasRule SRWeak ma ->
        ge ma mc ->
        Deriv cf mode ge hasRule atom g (MkModeAnn mc c) ->
        Deriv cf mode ge hasRule atom (MkModeAnn ma a : g) (MkModeAnn mc c)
    -- | Explicit contraction gated by @SRContr in sigma(ma)@.
    DContr ::
        hasRule SRContr ma ->
        Deriv cf mode ge hasRule atom (MkModeAnn ma a : MkModeAnn ma a : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn ma a : g) c
    -- | Cut rule, available only when @cf = WithCut@.
    DCut ::
        WfForm ge a m ->
        Deriv WithCut mode ge hasRule atom g1 (MkModeAnn m a) ->
        Deriv WithCut mode ge hasRule atom (MkModeAnn m a : g2) c ->
        Deriv WithCut mode ge hasRule atom (g1 ++ g2) c
    -- | Multiplicative unit right: @[] |- 1_m@.
    DOneR :: Deriv cf mode ge hasRule atom '[] (MkModeAnn m (FOne m))
    -- | Multiplicative unit left.
    DOneL ::
        ge m mc ->
        Deriv cf mode ge hasRule atom g (MkModeAnn mc c) ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FOne m) : g) (MkModeAnn mc c)
    -- | Multiplicative conjunction (tensor) right.
    DTensorR ::
        Deriv cf mode ge hasRule atom g1 (MkModeAnn m a) ->
        Deriv cf mode ge hasRule atom g2 (MkModeAnn m b) ->
        Deriv cf mode ge hasRule atom (g1 ++ g2) (MkModeAnn m (FTensor m a b))
    -- | Multiplicative conjunction (tensor) left.
    DTensorL ::
        Deriv cf mode ge hasRule atom (MkModeAnn m a : MkModeAnn m b : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FTensor m a b) : g) c
    -- | Linear/mode-uniform implication right.
    DLolliR ::
        Deriv cf mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn m b) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m (FLolli m a b))
    -- | Linear/mode-uniform implication left.
    DLolliL ::
        Deriv cf mode ge hasRule atom g1 (MkModeAnn m a) ->
        Deriv cf mode ge hasRule atom (MkModeAnn m b : g2) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FLolli m a b) : (g1 ++ g2)) c
    -- | Additive conjunction (with) right.
    DWithR ::
        Deriv cf mode ge hasRule atom g (MkModeAnn m a) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m b) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m (FWith m a b))
    -- | Additive conjunction first left rule.
    DWithL1 ::
        Deriv cf mode ge hasRule atom (MkModeAnn m a : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FWith m a b) : g) c
    -- | Additive conjunction second left rule.
    DWithL2 ::
        Deriv cf mode ge hasRule atom (MkModeAnn m b : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FWith m a b) : g) c
    -- | Additive disjunction first right rule.
    DPlusR1 ::
        Deriv cf mode ge hasRule atom g (MkModeAnn m a) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m (FPlus m a b))
    -- | Additive disjunction second right rule.
    DPlusR2 ::
        Deriv cf mode ge hasRule atom g (MkModeAnn m b) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m (FPlus m a b))
    -- | Additive disjunction left rule.
    DPlusL ::
        Deriv cf mode ge hasRule atom (MkModeAnn m a : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m b : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FPlus m a b) : g) c
    -- | Additive truth right rule (enforcing context independence @g >= m@).
    DTopR ::
        CtxGe ge m g ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m (FTop m))
    -- | Additive falsehood left rule (enforcing independence @m >= mc@ and @g >= mc@).
    DZeroL ::
        ge m mc ->
        CtxGe ge mc g ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FZero m) : g) (MkModeAnn mc c)
    -- | Upshift right rule (enforcing independence @g >= m@ and @m >= k@).
    DUpR ::
        ge m k ->
        CtxGe ge m g ->
        Deriv cf mode ge hasRule atom g (MkModeAnn k a) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m (FUp m k a))
    -- | Upshift left rule.
    DUpL ::
        ge m k ->
        Deriv cf mode ge hasRule atom (MkModeAnn k a : g) c ->
        Deriv cf mode ge hasRule atom (MkModeAnn m (FUp m k a) : g) c
    -- | Downshift right rule.
    DDownR ::
        ge m k ->
        Deriv cf mode ge hasRule atom g (MkModeAnn m a) ->
        Deriv cf mode ge hasRule atom g (MkModeAnn k (FDown m k a))
    -- | Downshift left rule (enforcing independence @k >= mc@).
    DDownL ::
        ge m k ->
        ge k mc ->
        Deriv cf mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn mc c) ->
        Deriv cf mode ge hasRule atom (MkModeAnn k (FDown m k a) : g) (MkModeAnn mc c)

{- | Every valid derivation satisfies the declaration of independence:
@gamma |- c_mc@ implies @gamma >= mc@.
-}
derivIndependence ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {gamma :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Deriv cf mode ge hasRule atom gamma (MkModeAnn mc c) ->
    CtxGe ge mc gamma
derivIndependence mt DId = CtxGeCons (mtRefl mt) CtxGeNil
derivIndependence mt (DExch p d) = permCtxGe (permSym p) (derivIndependence mt d)
derivIndependence mt (DWeak _ gac d) = CtxGeCons gac (derivIndependence mt d)
derivIndependence mt (DContr _ d) =
    case derivIndependence mt d of
        CtxGeCons gac (CtxGeCons _ rest) -> CtxGeCons gac rest
derivIndependence mt (DCut _ d1 d2) =
    case derivIndependence mt d2 of
        CtxGeCons gmc g2ge ->
            ctxGeAppend (ctxGeTrans mt (derivIndependence mt d1) gmc) g2ge
derivIndependence _ DOneR = CtxGeNil
derivIndependence mt (DOneL gmc d) = CtxGeCons gmc (derivIndependence mt d)
derivIndependence mt (DTensorR d1 d2) =
    ctxGeAppend (derivIndependence mt d1) (derivIndependence mt d2)
derivIndependence mt (DTensorL d) =
    case derivIndependence mt d of
        CtxGeCons gmc (CtxGeCons _ rest) -> CtxGeCons gmc rest
derivIndependence mt (DLolliR d) =
    case derivIndependence mt d of
        CtxGeCons _ rest -> rest
derivIndependence mt (DLolliL d1 d2) =
    case derivIndependence mt d2 of
        CtxGeCons gmc g2ge ->
            CtxGeCons gmc (ctxGeAppend (ctxGeTrans mt (derivIndependence mt d1) gmc) g2ge)
derivIndependence mt (DWithR d1 _) = derivIndependence mt d1
derivIndependence mt (DWithL1 d) =
    case derivIndependence mt d of
        CtxGeCons gmc rest -> CtxGeCons gmc rest
derivIndependence mt (DWithL2 d) =
    case derivIndependence mt d of
        CtxGeCons gmc rest -> CtxGeCons gmc rest
derivIndependence mt (DPlusR1 d) = derivIndependence mt d
derivIndependence mt (DPlusR2 d) = derivIndependence mt d
derivIndependence mt (DPlusL d1 _) =
    case derivIndependence mt d1 of
        CtxGeCons gmc rest -> CtxGeCons gmc rest
derivIndependence _ (DTopR gge) = gge
derivIndependence _ (DZeroL gmc gge) = CtxGeCons gmc gge
derivIndependence _ (DUpR _ gge _) = gge
derivIndependence mt (DUpL gmk d) =
    case derivIndependence mt d of
        CtxGeCons gkc rest -> CtxGeCons (mtTrans mt gmk gkc) rest
derivIndependence mt (DDownR gmk d) = ctxGeTrans mt (derivIndependence mt d) gmk
derivIndependence mt (DDownL _ gkc d) =
    case derivIndependence mt d of
        CtxGeCons _ rest -> CtxGeCons gkc rest

{- | Counterexample obstruction (Pruiksma et al. 2018, Example 2): in
'lnlModeTheory', a linear proposition @P_L@ cannot derive the unrestricted
upshift @up^U_L P_L@, because independence requires @L >= U@.
-}
lnlIndependenceBlocksLinearUp ::
    forall {cf :: CutFlag} {atom :: Type} {p :: atom}.
    Deriv cf LNLMode LNLGe LNLHasRule atom '[MkModeAnn ModeL (FAtom ModeL p)] (MkModeAnn ModeU (FUp ModeU ModeL (FAtom ModeL p))) ->
    Void
lnlIndependenceBlocksLinearUp d =
    case derivIndependence lnlModeTheory d of
        CtxGeCons gLU CtxGeNil -> lnlNotLGeU gLU

-- ---------------------------------------------------------------------------
-- 3. Context spine, permutation, weakening, and contraction helpers
-- ---------------------------------------------------------------------------

-- | Right identity of @(++)@ driven by a 'CtxGe' spine witness.
ctxGeAppendNilR ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge m xs ->
    (xs ++ '[]) :~: xs
ctxGeAppendNilR CtxGeNil = Refl
ctxGeAppendNilR (CtxGeCons _ rest) =
    case ctxGeAppendNilR rest of
        Refl -> Refl

-- | Associativity of @(++)@ driven by a 'CtxGe' spine witness.
ctxGeAppendAssoc ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} (ys :: [ModeAnn mode (Form mode atom)]) (zs :: [ModeAnn mode (Form mode atom)]).
    CtxGe ge m xs ->
    ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
ctxGeAppendAssoc CtxGeNil = Refl
ctxGeAppendAssoc (CtxGeCons _ rest) =
    case ctxGeAppendAssoc @ys @zs rest of
        Refl -> Refl

-- | Extend a permutation on the right of @(++)@ driven by a 'CtxGe' spine witness.
ctxGePermAppendR ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {m :: mode} {zs :: [ModeAnn mode (Form mode atom)]} {xs :: [ModeAnn mode (Form mode atom)]} {ys :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge m zs ->
    Perm xs ys ->
    Perm (zs ++ xs) (zs ++ ys)
ctxGePermAppendR CtxGeNil p = p
ctxGePermAppendR (CtxGeCons _ rest) p = PermSkip (ctxGePermAppendR rest p)

-- | Pull an element past a prefix driven by a 'CtxGe' spine witness.
permPullGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} (x :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]).
    CtxGe ge m xs ->
    Perm (xs ++ (x : ys)) (x : (xs ++ ys))
permPullGe CtxGeNil = PermRefl
permPullGe (CtxGeCons _ rest) = PermTrans (PermSkip (permPullGe @x @ys rest)) PermSwap

-- | Pull an element past a prefix driven by a 'CtxHasRule' spine witness.
permPullHR ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {r :: StructRule} {xs :: [ModeAnn mode (Form mode atom)]} (x :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]).
    CtxHasRule hasRule r xs ->
    Perm (xs ++ (x : ys)) (x : (xs ++ ys))
permPullHR CtxHasRuleNil = PermRefl
permPullHR (CtxHasRuleCons _ rest) = PermTrans (PermSkip (permPullHR @x @ys rest)) PermSwap

-- | Swap two adjacent context segments driven by 'CtxGe' spine witnesses.
permSwapPrefix ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {m1 :: mode} {m2 :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {ys :: [ModeAnn mode (Form mode atom)]} (zs :: [ModeAnn mode (Form mode atom)]).
    CtxGe ge m1 xs ->
    CtxGe ge m2 ys ->
    Perm (xs ++ (ys ++ zs)) (ys ++ (xs ++ zs))
permSwapPrefix CtxGeNil _ = PermRefl
permSwapPrefix (CtxGeCons _ rest) ysGe = step rest ysGe
  where
    step ::
        forall {n :: mode} {x :: Form mode atom} {xs3 :: [ModeAnn mode (Form mode atom)]}.
        CtxGe ge m1 xs3 ->
        CtxGe ge m2 ys ->
        Perm ((MkModeAnn n x : xs3) ++ (ys ++ zs)) (ys ++ ((MkModeAnn n x : xs3) ++ zs))
    step xsRest ysG =
        PermTrans
            (PermSkip (permSwapPrefix @zs xsRest ysG))
            (permSym (permPullGe @(MkModeAnn n x) @(xs3 ++ zs) ysG))

-- | Weaken an entire context @g@ onto a derivation when @SRWeak in sigma(g)@ and @g >= mc@.
ctxWeaken ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {g :: [ModeAnn mode (Form mode atom)]} {rest :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    CtxHasRule hasRule SRWeak g ->
    CtxGe ge mc g ->
    Deriv cf mode ge hasRule atom rest (MkModeAnn mc c) ->
    Deriv cf mode ge hasRule atom (g ++ rest) (MkModeAnn mc c)
ctxWeaken CtxHasRuleNil CtxGeNil d = d
ctxWeaken (CtxHasRuleCons hw restW) (CtxGeCons gxc restGe) d =
    DWeak hw gxc (ctxWeaken restW restGe d)

-- | Contract two adjacent copies of context @g@ when @SRContr in sigma(g)@.
ctxContract ::
    forall {mode :: Type} {atom :: Type} (rest :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {g :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxHasRule hasRule SRContr g ->
    Deriv cf mode ge hasRule atom (g ++ (g ++ rest)) c ->
    Deriv cf mode ge hasRule atom (g ++ rest) c
ctxContract CtxHasRuleNil d = d
ctxContract (CtxHasRuleCons (hx :: hasRule SRContr n) (restHR :: CtxHasRule hasRule SRContr xs)) (d :: Deriv cf mode ge hasRule atom ((MkModeAnn n x : xs) ++ ((MkModeAnn n x : xs) ++ rest)) c) =
    let d1 = DExch (PermSkip (permSym (permPullHR @(MkModeAnn n x) @(xs ++ rest) restHR))) d
        d2 = DContr hx d1
        pMove = PermTrans (ctxGePermAppendR_HR restHR (permPullHR @(MkModeAnn n x) @rest restHR)) (permPullHR @(MkModeAnn n x) @(xs ++ rest) restHR)
        d3 = DExch (permSym (permPullHR @(MkModeAnn n x) @rest restHR)) (ctxContract @(MkModeAnn n x : rest) restHR (DExch pMove d2))
     in d3
  where
    ctxGePermAppendR_HR ::
        forall {zs :: [ModeAnn mode (Form mode atom)]} {xs1 :: [ModeAnn mode (Form mode atom)]} {ys1 :: [ModeAnn mode (Form mode atom)]}.
        CtxHasRule hasRule SRContr zs ->
        Perm xs1 ys1 ->
        Perm (zs ++ xs1) (zs ++ ys1)
    ctxGePermAppendR_HR CtxHasRuleNil p = p
    ctxGePermAppendR_HR (CtxHasRuleCons _ r) p = PermSkip (ctxGePermAppendR_HR r p)

-- ---------------------------------------------------------------------------
-- 4. Compound identity expansion (Pruiksma et al. 2018, Theorem 5)
-- ---------------------------------------------------------------------------

{- | Identity expansion (Pruiksma et al. 2018, Theorem 5): for every well-formed
proposition @a@ at mode @m@, there is a cut-free derivation of @[a_m] |- a_m@
whose only identity leaves are atomic ('DId').
-}
idExpand ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {a :: Form mode atom} {m :: mode}.
    ModeTheory mode ge hasRule ->
    WfForm ge a m ->
    Deriv cf mode ge hasRule atom '[MkModeAnn m a] (MkModeAnn m a)
idExpand _ WfAtom = DId
idExpand mt WfOne = DOneL (mtRefl mt) DOneR
idExpand mt (WfTensor wa wb) =
    DTensorL (DTensorR (idExpand mt wa) (idExpand mt wb))
idExpand mt (WfLolli wa wb) =
    DLolliR (DExch PermSwap (DLolliL (idExpand mt wa) (idExpand mt wb)))
idExpand mt (WfWith wa wb) =
    DWithR (DWithL1 (idExpand mt wa)) (DWithL2 (idExpand mt wb))
idExpand mt (WfPlus wa wb) =
    DPlusL (DPlusR1 (idExpand mt wa)) (DPlusR2 (idExpand mt wb))
idExpand mt WfTop = DTopR (CtxGeCons (mtRefl mt) CtxGeNil)
idExpand mt WfZero = DZeroL (mtRefl mt) CtxGeNil
idExpand mt (WfUp gmk wa) =
    DUpR gmk (CtxGeCons (mtRefl mt) CtxGeNil) (DUpL gmk (idExpand mt wa))
idExpand mt (WfDown gmk wa) =
    DDownL gmk (mtRefl mt) (DDownR gmk (idExpand mt wa))

-- ---------------------------------------------------------------------------
-- 5. Cut-free shift invertibility and shift adjunction
-- ---------------------------------------------------------------------------

-- | Right invertibility of 'FUp' in cut-free derivations.
invertUpR ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    Deriv CutFree mode ge hasRule atom g (MkModeAnn m (FUp m k a)) ->
    Deriv CutFree mode ge hasRule atom g (MkModeAnn k a)
invertUpR mt gmk (DExch p d) = DExch p (invertUpR mt gmk d)
invertUpR mt gmk (DWeak hw gxm d) =
    DWeak hw (mtTrans mt gxm gmk) (invertUpR mt gmk d)
invertUpR mt gmk (DContr hc d) = DContr hc (invertUpR mt gmk d)
invertUpR mt gmk (DOneL grm d) =
    DOneL (mtTrans mt grm gmk) (invertUpR mt gmk d)
invertUpR mt gmk (DTensorL d) = DTensorL (invertUpR mt gmk d)
invertUpR mt gmk (DLolliL d1 d2) = DLolliL d1 (invertUpR mt gmk d2)
invertUpR mt gmk (DWithL1 d) = DWithL1 (invertUpR mt gmk d)
invertUpR mt gmk (DWithL2 d) = DWithL2 (invertUpR mt gmk d)
invertUpR mt gmk (DPlusL d1 d2) =
    DPlusL (invertUpR mt gmk d1) (invertUpR mt gmk d2)
invertUpR mt gmk (DZeroL grm gge) =
    DZeroL (mtTrans mt grm gmk) (ctxGeTrans mt gge gmk)
invertUpR _ _ (DUpR _ _ d) = d
invertUpR mt gmk (DUpL g1 d) = DUpL g1 (invertUpR mt gmk d)
invertUpR mt gmk (DDownL g1 g2m d) =
    DDownL g1 (mtTrans mt g2m gmk) (invertUpR mt gmk d)

{- | Mask witnessing that context @g'@ is obtained from @g@ by unboxing zero or
more occurrences of @MkModeAnn k (FDown m k a)@ to @MkModeAnn m a@.
-}
type UnboxDown ::
    forall {mode :: Type} {atom :: Type}.
    mode ->
    mode ->
    Form mode atom ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data UnboxDown m k a g g' where
    UDNil :: UnboxDown m k a '[] '[]
    UDKeep :: UnboxDown m k a xs ys -> UnboxDown m k a (x : xs) (x : ys)
    UDUnbox :: UnboxDown m k a xs ys -> UnboxDown m k a (MkModeAnn k (FDown m k a) : xs) (MkModeAnn m a : ys)

-- | Identity unboxing mask (unboxes zero occurrences).
unboxNone ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {r :: mode} {m :: mode} {k :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge r g ->
    UnboxDown m k a g g
unboxNone CtxGeNil = UDNil
unboxNone (CtxGeCons _ rest) = UDKeep (unboxNone rest)

-- | Result of transporting an 'UnboxDown' mask across a permutation.
type UnboxPermRes ::
    forall {mode :: Type} {atom :: Type}.
    mode ->
    mode ->
    Form mode atom ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data UnboxPermRes m k a g2 g1' where
    MkUnboxPermRes ::
        Perm g1' g2' ->
        UnboxDown m k a g2 g2' ->
        UnboxPermRes m k a g2 g1'

-- | Transport an 'UnboxDown' mask across a context permutation.
unboxPerm ::
    forall {mode :: Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g1' :: [ModeAnn mode (Form mode atom)]}.
    Perm g1 g2 ->
    UnboxDown m k a g1 g1' ->
    UnboxPermRes m k a g2 g1'
unboxPerm PermRefl ud = MkUnboxPermRes PermRefl ud
unboxPerm PermSwap (UDKeep (UDKeep ud)) = MkUnboxPermRes PermSwap (UDKeep (UDKeep ud))
unboxPerm PermSwap (UDKeep (UDUnbox ud)) = MkUnboxPermRes PermSwap (UDUnbox (UDKeep ud))
unboxPerm PermSwap (UDUnbox (UDKeep ud)) = MkUnboxPermRes PermSwap (UDKeep (UDUnbox ud))
unboxPerm PermSwap (UDUnbox (UDUnbox ud)) = MkUnboxPermRes PermSwap (UDUnbox (UDUnbox ud))
unboxPerm (PermSkip p) (UDKeep ud) =
    case unboxPerm p ud of
        MkUnboxPermRes p' ud' -> MkUnboxPermRes (PermSkip p') (UDKeep ud')
unboxPerm (PermSkip p) (UDUnbox ud) =
    case unboxPerm p ud of
        MkUnboxPermRes p' ud' -> MkUnboxPermRes (PermSkip p') (UDUnbox ud')
unboxPerm (PermTrans p q) ud =
    case unboxPerm p ud of
        MkUnboxPermRes p' ud1 ->
            case unboxPerm q ud1 of
                MkUnboxPermRes q' ud2 -> MkUnboxPermRes (PermTrans p' q') ud2

-- | Result of splitting an 'UnboxDown' mask across @(++)@.
type SplitUnbox ::
    forall {mode :: Type} {atom :: Type}.
    mode ->
    mode ->
    Form mode atom ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data SplitUnbox m k a g1 g2 g' where
    MkSplitUnbox ::
        UnboxDown m k a g1 g1' ->
        UnboxDown m k a g2 g2' ->
        SplitUnbox m k a g1 g2 (g1' ++ g2')

-- | Split an 'UnboxDown' mask across list concatenation driven by 'CtxGe'.
unboxSplit ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {r :: mode} {m :: mode} {k :: mode} {a :: Form mode atom} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge r g1 ->
    UnboxDown m k a (g1 ++ g2) g' ->
    SplitUnbox m k a g1 g2 g'
unboxSplit CtxGeNil ud = MkSplitUnbox UDNil ud
unboxSplit (CtxGeCons _ g1rest) (UDKeep ud) =
    case unboxSplit g1rest ud of
        MkSplitUnbox u1 u2 -> MkSplitUnbox (UDKeep u1) u2
unboxSplit (CtxGeCons _ g1rest) (UDUnbox ud) =
    case unboxSplit g1rest ud of
        MkSplitUnbox u1 u2 -> MkSplitUnbox (UDUnbox u1) u2

-- | Preserve context independence under 'UnboxDown' because @m >= k@.
unboxCtxGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {r :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    UnboxDown m k a g g' ->
    CtxGe ge r g ->
    CtxGe ge r g'
unboxCtxGe _ _ UDNil CtxGeNil = CtxGeNil
unboxCtxGe mt gmk (UDKeep ud) (CtxGeCons gxr rest) =
    CtxGeCons gxr (unboxCtxGe mt gmk ud rest)
unboxCtxGe mt gmk (UDUnbox ud) (CtxGeCons gkr rest) =
    CtxGeCons (mtTrans mt gmk gkr) (unboxCtxGe mt gmk ud rest)

{- | Left invertibility of 'FDown' in cut-free derivations: unboxing any subset
of @FDown m k a@ antecedents preserves derivability without introducing cuts.
Uses mode monotonicity ('mtMono') for both weakening and contraction.
-}
invertDownL ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    UnboxDown m k a g g' ->
    Deriv CutFree mode ge hasRule atom g c ->
    Deriv CutFree mode ge hasRule atom g' c
invertDownL _ _ (UDKeep UDNil) DId = DId
invertDownL mt gmk ud (DExch p d) =
    case unboxPerm p ud of
        MkUnboxPermRes p' ud' -> DExch p' (invertDownL mt gmk ud' d)
invertDownL mt gmk (UDKeep ud) (DWeak hw gxc d) =
    DWeak hw gxc (invertDownL mt gmk ud d)
invertDownL mt gmk (UDUnbox ud) (DWeak hw gkc d) =
    DWeak (mtMono mt gmk hw) (mtTrans mt gmk gkc) (invertDownL mt gmk ud d)
invertDownL mt gmk (UDKeep ud) (DContr hc d) =
    DContr hc (invertDownL mt gmk (UDKeep (UDKeep ud)) d)
invertDownL mt gmk (UDUnbox ud) (DContr hc d) =
    DContr (mtMono mt gmk hc) (invertDownL mt gmk (UDUnbox (UDUnbox ud)) d)
invertDownL _ _ UDNil DOneR = DOneR
invertDownL mt gmk (UDKeep ud) (DOneL grc d) =
    DOneL grc (invertDownL mt gmk ud d)
invertDownL mt gmk ud (DTensorR d1 d2) =
    case unboxSplit (derivIndependence mt d1) ud of
        MkSplitUnbox u1 u2 ->
            DTensorR (invertDownL mt gmk u1 d1) (invertDownL mt gmk u2 d2)
invertDownL mt gmk (UDKeep ud) (DTensorL d) =
    DTensorL (invertDownL mt gmk (UDKeep (UDKeep ud)) d)
invertDownL mt gmk ud (DLolliR d) =
    DLolliR (invertDownL mt gmk (UDKeep ud) d)
invertDownL mt gmk (UDKeep ud) (DLolliL d1 d2) =
    case unboxSplit (derivIndependence mt d1) ud of
        MkSplitUnbox u1 u2 ->
            DLolliL (invertDownL mt gmk u1 d1) (invertDownL mt gmk (UDKeep u2) d2)
invertDownL mt gmk ud (DWithR d1 d2) =
    DWithR (invertDownL mt gmk ud d1) (invertDownL mt gmk ud d2)
invertDownL mt gmk (UDKeep ud) (DWithL1 d) =
    DWithL1 (invertDownL mt gmk (UDKeep ud) d)
invertDownL mt gmk (UDKeep ud) (DWithL2 d) =
    DWithL2 (invertDownL mt gmk (UDKeep ud) d)
invertDownL mt gmk ud (DPlusR1 d) =
    DPlusR1 (invertDownL mt gmk ud d)
invertDownL mt gmk ud (DPlusR2 d) =
    DPlusR2 (invertDownL mt gmk ud d)
invertDownL mt gmk (UDKeep ud) (DPlusL d1 d2) =
    DPlusL (invertDownL mt gmk (UDKeep ud) d1) (invertDownL mt gmk (UDKeep ud) d2)
invertDownL mt gmk ud (DTopR gge) =
    DTopR (unboxCtxGe mt gmk ud gge)
invertDownL mt gmk (UDKeep ud) (DZeroL grc gge) =
    DZeroL grc (unboxCtxGe mt gmk ud gge)
invertDownL mt gmk ud (DUpR g1 gge d) =
    DUpR g1 (unboxCtxGe mt gmk ud gge) (invertDownL mt gmk ud d)
invertDownL mt gmk (UDKeep ud) (DUpL g1 d) =
    DUpL g1 (invertDownL mt gmk (UDKeep ud) d)
invertDownL mt gmk ud (DDownR g1 d) =
    DDownR g1 (invertDownL mt gmk ud d)
invertDownL mt gmk (UDKeep ud) (DDownL g1 g2 d) =
    DDownL g1 g2 (invertDownL mt gmk (UDKeep ud) d)
invertDownL mt gmk (UDUnbox ud) (DDownL _ _ d) =
    invertDownL mt gmk (UDKeep ud) d

-- | Specialized head-position left invertibility of 'FDown'.
invertDownLHead ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn k (FDown m k a) : g) (MkModeAnn mc c) ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn mc c)
invertDownLHead mt gmk d =
    case derivIndependence mt d of
        CtxGeCons _ gge -> invertDownL mt gmk (UDUnbox (unboxNone gge)) d

-- | Unit of the shift adjunction @FDown m k -| FUp m k@: @A_m |- up^m_k (down^m_k A_m)@.
shiftUnit ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    WfForm ge a m ->
    Deriv cf mode ge hasRule atom '[MkModeAnn m a] (MkModeAnn m (FUp m k (FDown m k a)))
shiftUnit mt gmk wa =
    DUpR gmk (CtxGeCons (mtRefl mt) CtxGeNil) (DDownR gmk (idExpand mt wa))

-- | Counit of the shift adjunction @FDown m k -| FUp m k@: @down^m_k (up^m_k A_k) |- A_k@.
shiftCounit ::
    forall {cf :: CutFlag} {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    WfForm ge a k ->
    Deriv cf mode ge hasRule atom '[MkModeAnn k (FDown m k (FUp m k a))] (MkModeAnn k a)
shiftCounit mt gmk wa =
    DDownL gmk (mtRefl mt) (DUpL gmk (idExpand mt wa))

{- | Right transpose of the shift adjunction @FDown m k -| FUp m k@:
from @(down^m_k a)_k : g |- b_k@ (with @g >= m@) derive @a_m : g |- (up^m_k b)_m@.
-}
shiftAdjRight ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom} {b :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    CtxGe ge m g ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn k (FDown m k a) : g) (MkModeAnn k b) ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn m (FUp m k b))
shiftAdjRight mt gmk gge d =
    DUpR gmk (CtxGeCons (mtRefl mt) gge) (invertDownLHead mt gmk d)

{- | Left transpose of the shift adjunction @FDown m k -| FUp m k@:
from @a_m : g |- (up^m_k b)_m@ derive @(down^m_k a)_k : g |- b_k@.
-}
shiftAdjLeft ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {m :: mode} {k :: mode} {a :: Form mode atom} {b :: Form mode atom} {g :: [ModeAnn mode (Form mode atom)]}.
    ModeTheory mode ge hasRule ->
    ge m k ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn m a : g) (MkModeAnn m (FUp m k b)) ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn k (FDown m k a) : g) (MkModeAnn k b)
shiftAdjLeft mt gmk d =
    DDownL gmk (mtRefl mt) (invertUpR mt gmk d)

-- ---------------------------------------------------------------------------
-- 6. Multicut admissibility and cut elimination (Pruiksma et al. 2018, Thms 3-4)
-- ---------------------------------------------------------------------------

{- | Mask witnessing that @g'@ is obtained from @g@ by deleting exactly @n@
occurrences of the cut entry @a@.
-}
type DelCopies ::
    forall {mode :: Type} {atom :: Type}.
    ModeAnn mode (Form mode atom) ->
    Nat ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data DelCopies a n g g' where
    DCNil :: DelCopies a Zero '[] '[]
    DCKeep :: DelCopies a n xs ys -> DelCopies a n (x : xs) (x : ys)
    DCDel :: DelCopies a n xs ys -> DelCopies a (Succ n) (a : xs) ys

{- | Multiplicity side condition for @n = Succ k@ deleted copies: @k = Zero@
(one copy) needs no structural rule; @k = Succ _@ (two or more copies) requires
contraction @SRContr in sigma(m)@.
-}
type MultiContr ::
    forall {mode :: Type}.
    (StructRule -> mode -> Type) ->
    mode ->
    Nat ->
    Type
data MultiContr hasRule m k where
    MCOne :: MultiContr hasRule m Zero
    MCMany :: hasRule SRContr m -> MultiContr hasRule m (Succ k)

-- | Extract a 'MultiContr' witness for any non-zero predecessor when contraction is available.
mkMultiContr ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {m :: mode} {k :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    hasRule SRContr m ->
    DelCopies a (Succ k) g g' ->
    MultiContr hasRule m k
mkMultiContr hc (DCKeep del) = mkMultiContr hc del
mkMultiContr hc (DCDel del) = case del of
    DCNil -> MCOne
    DCKeep _ -> mkMultiContrZeroOrMany hc del
    DCDel _ -> MCMany hc

-- | Helper distinguishing zero vs positive counts in 'DelCopies'.
mkMultiContrZeroOrMany ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {m :: mode} {k :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    hasRule SRContr m ->
    DelCopies a k g g' ->
    MultiContr hasRule m k
mkMultiContrZeroOrMany _ DCNil = MCOne
mkMultiContrZeroOrMany hc (DCKeep del) = mkMultiContrZeroOrMany hc del
mkMultiContrZeroOrMany hc (DCDel _) = MCMany hc

-- | Build a zero-deletion mask from a 'CtxGe' spine witness.
delNone ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {r :: mode} {a :: ModeAnn mode (Form mode atom)} {g :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge r g ->
    DelCopies a Zero g g
delNone CtxGeNil = DCNil
delNone (CtxGeCons _ rest) = DCKeep (delNone rest)

-- | Deleting zero occurrences leaves the context unchanged.
delZeroEq ::
    forall {mode :: Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies a Zero g g' ->
    g :~: g'
delZeroEq DCNil = Refl
delZeroEq (DCKeep del) =
    case delZeroEq del of
        Refl -> Refl

-- | Deleting occurrences preserves context independence.
delCtxGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {r :: mode} {a :: ModeAnn mode (Form mode atom)} {n :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies a n g g' ->
    CtxGe ge r g ->
    CtxGe ge r g'
delCtxGe DCNil CtxGeNil = CtxGeNil
delCtxGe (DCKeep del) (CtxGeCons gxr rest) = CtxGeCons gxr (delCtxGe del rest)
delCtxGe (DCDel del) (CtxGeCons _ rest) = delCtxGe del rest

-- | Any non-empty deletion mask extracts @m >= r@ from @g >= r@.
delModeGe ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {r :: mode} {m :: mode} {a :: Form mode atom} {k :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies (MkModeAnn m a) (Succ k) g g' ->
    CtxGe ge r g ->
    ge m r
delModeGe (DCKeep del) (CtxGeCons _ rest) = delModeGe del rest
delModeGe (DCDel _) (CtxGeCons gmr _) = gmr

-- | Result of transporting 'DelCopies' across a permutation.
type DelPermRes ::
    forall {mode :: Type} {atom :: Type}.
    ModeAnn mode (Form mode atom) ->
    Nat ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data DelPermRes a n g2 g1' where
    MkDelPermRes ::
        Perm g1' g2' ->
        DelCopies a n g2 g2' ->
        DelPermRes a n g2 g1'

-- | Transport a 'DelCopies' mask across a context permutation.
delPerm ::
    forall {mode :: Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {n :: Nat} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g1' :: [ModeAnn mode (Form mode atom)]}.
    Perm g1 g2 ->
    DelCopies a n g1 g1' ->
    DelPermRes a n g2 g1'
delPerm PermRefl del = MkDelPermRes PermRefl del
delPerm PermSwap (DCKeep (DCKeep del)) = MkDelPermRes PermSwap (DCKeep (DCKeep del))
delPerm PermSwap (DCKeep (DCDel del)) = MkDelPermRes PermRefl (DCDel (DCKeep del))
delPerm PermSwap (DCDel (DCKeep del)) = MkDelPermRes PermRefl (DCKeep (DCDel del))
delPerm PermSwap (DCDel (DCDel del)) = MkDelPermRes PermRefl (DCDel (DCDel del))
delPerm (PermSkip p) (DCKeep del) =
    case delPerm p del of
        MkDelPermRes p' del' -> MkDelPermRes (PermSkip p') (DCKeep del')
delPerm (PermSkip p) (DCDel del) =
    case delPerm p del of
        MkDelPermRes p' del' -> MkDelPermRes p' (DCDel del')
delPerm (PermTrans p q) del =
    case delPerm p del of
        MkDelPermRes p' del1 ->
            case delPerm q del1 of
                MkDelPermRes q' del2 -> MkDelPermRes (PermTrans p' q') del2

-- | Result of splitting 'DelCopies' across @(++)@.
type SplitDel ::
    forall {mode :: Type} {atom :: Type}.
    ModeAnn mode (Form mode atom) ->
    Nat ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data SplitDel a n g1 g2 g' where
    MkSplitDel ::
        DelCopies a n1 g1 g1' ->
        DelCopies a n2 g2 g2' ->
        (plus n1 n2 :~: n) ->
        SplitDel a n g1 g2 (g1' ++ g2')

-- | Split a 'DelCopies' mask across list concatenation driven by 'CtxGe'.
delSplit ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {atom :: Type} {r :: mode} {a :: ModeAnn mode (Form mode atom)} {n :: Nat} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge r g1 ->
    DelCopies a n (g1 ++ g2) g' ->
    SplitDel a n g1 g2 g'
delSplit CtxGeNil del = MkSplitDel DCNil del Refl
delSplit (CtxGeCons _ g1rest) (DCKeep del) =
    case delSplit g1rest del of
        MkSplitDel d1 d2 eqN -> MkSplitDel (DCKeep d1) d2 eqN
delSplit (CtxGeCons _ g1rest) (DCDel del) =
    case delSplit g1rest del of
        MkSplitDel d1 d2 Refl -> MkSplitDel (DCDel d1) d2 Refl

-- | Decide whether a 'DelCopies' mask deletes zero or at least one occurrence.
type DelZeroOrPos ::
    forall {mode :: Type} {atom :: Type}.
    ModeAnn mode (Form mode atom) ->
    Nat ->
    [ModeAnn mode (Form mode atom)] ->
    [ModeAnn mode (Form mode atom)] ->
    Type
data DelZeroOrPos a n g g' where
    DZZero :: (n :~: Zero) -> (g :~: g') -> DelZeroOrPos a n g g'
    DZPos :: (n :~: Succ k) -> DelCopies a (Succ k) g g' -> DelZeroOrPos a n g g'

-- | Classify a 'DelCopies' mask as empty or positive.
classifyDel ::
    forall {mode :: Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {n :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies a n g g' ->
    DelZeroOrPos a n g g'
classifyDel DCNil = DZZero Refl Refl
classifyDel (DCKeep del) =
    case classifyDel del of
        DZZero Refl Refl -> DZZero Refl Refl
        DZPos Refl delP -> DZPos Refl (DCKeep delP)
classifyDel (DCDel del) = DZPos Refl (DCDel del)

-- | Extract @hasRule SRContr m@ from @plus (Succ n1) (Succ n2) :~: Succ k@ and @MultiContr@.
contrFromSplitPos ::
    forall {mode :: Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {m :: mode} {n1 :: Nat} {n2 :: Nat} {k :: Nat} {g1 :: [ModeAnn mode (Form mode atom)]} {g1' :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g2' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies a (Succ n1) g1 g1' ->
    DelCopies a (Succ n2) g2 g2' ->
    (plus (Succ n1) (Succ n2) :~: Succ k) ->
    MultiContr hasRule m k ->
    hasRule SRContr m
contrFromSplitPos _ _ Refl (MCMany hc) = hc

-- | Prove @plus n Zero :~: n@ using a 'DelCopies' witness as spine for @n@.
delPlusZero ::
    forall {mode :: Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {n :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies a n g g' ->
    plus n Zero :~: n
delPlusZero DCNil = Refl
delPlusZero (DCKeep del) = delPlusZero del
delPlusZero (DCDel del) =
    case delPlusZero del of
        Refl -> Refl

-- | Extract @n :~: m@ from @plus n Zero :~: m@ using a 'DelCopies' spine witness.
eqPlusZero ::
    forall {mode :: Type} {atom :: Type} {a :: ModeAnn mode (Form mode atom)} {n :: Nat} {m :: Nat} {g :: [ModeAnn mode (Form mode atom)]} {g' :: [ModeAnn mode (Form mode atom)]}.
    DelCopies a n g g' ->
    (plus n Zero :~: m) ->
    (n :~: m)
eqPlusZero del eq =
    case delPlusZero del of
        Refl -> eq

-- | Pull a head-after-prefix element to the front of a derivation context.
pullToHead ::
    forall {mode :: Type} {atom :: Type} (x :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom (xs ++ (x : ys)) c ->
    Deriv cf mode ge hasRule atom (x : (xs ++ ys)) c
pullToHead xsGe d = DExch (permSym (permPullGe @x @ys xsGe)) d

-- | Push the head formula behind a prefix in a derivation context.
pushFromHead ::
    forall {mode :: Type} {atom :: Type} (ys :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {x :: ModeAnn mode (Form mode atom)} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom (x : (xs ++ ys)) c ->
    Deriv cf mode ge hasRule atom (xs ++ (x : ys)) c
pushFromHead xsGe d = DExch (permPullGe @x @ys xsGe) d

-- | Push the head formula behind a prefix, pinning both head and tail from a 'DCKeep' mask.
pushFromHeadKeep ::
    forall {mode :: Type} {atom :: Type} {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {x :: ModeAnn mode (Form mode atom)} {ys :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)} {cutF :: ModeAnn mode (Form mode atom)} {n :: Nat} {gTail :: [ModeAnn mode (Form mode atom)]}.
    CtxGe ge m xs ->
    DelCopies cutF n (x : gTail) (x : ys) ->
    Deriv cf mode ge hasRule atom (x : (xs ++ ys)) c ->
    Deriv cf mode ge hasRule atom (xs ++ (x : ys)) c
pushFromHeadKeep xsGe _ d = DExch (permPullGe @x @ys xsGe) d

-- | Pull two adjacent elements behind a prefix to the front of a derivation context.
pullToHead2 ::
    forall {mode :: Type} {atom :: Type} (x :: ModeAnn mode (Form mode atom)) (y :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom (xs ++ (x : y : ys)) c ->
    Deriv cf mode ge hasRule atom (x : y : (xs ++ ys)) c
pullToHead2 xsGe d =
    DExch (PermTrans (PermSkip (permSym (permPullGe @y @ys xsGe))) (permSym (permPullGe @x @(y : ys) xsGe))) d

-- | Reassociate @(xs ++ ys) ++ zs@ to @xs ++ (ys ++ zs)@ in a derivation context.
assocDerivR ::
    forall {mode :: Type} {atom :: Type} (ys :: [ModeAnn mode (Form mode atom)]) (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom ((xs ++ ys) ++ zs) c ->
    Deriv cf mode ge hasRule atom (xs ++ (ys ++ zs)) c
assocDerivR xsGe d = case ctxGeAppendAssoc @ys @zs xsGe of Refl -> d

-- | Reassociate @xs ++ (ys ++ zs)@ to @(xs ++ ys) ++ zs@ in a derivation context.
assocDerivL ::
    forall {mode :: Type} {atom :: Type} (ys :: [ModeAnn mode (Form mode atom)]) (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom (xs ++ (ys ++ zs)) c ->
    Deriv cf mode ge hasRule atom ((xs ++ ys) ++ zs) c
assocDerivL xsGe d = case ctxGeAppendAssoc @ys @zs xsGe of Refl -> d

-- | Reassociate @h : (xs ++ (ys ++ zs))@ to @h : ((xs ++ ys) ++ zs)@.
underHeadAssocL ::
    forall {mode :: Type} {atom :: Type} (ys :: [ModeAnn mode (Form mode atom)]) (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {h :: ModeAnn mode (Form mode atom)} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom (h : (xs ++ (ys ++ zs))) c ->
    Deriv cf mode ge hasRule atom (h : ((xs ++ ys) ++ zs)) c
underHeadAssocL xsGe d = case ctxGeAppendAssoc @ys @zs xsGe of Refl -> d

-- | Reassociate @h : ((xs ++ ys) ++ zs)@ to @h : (xs ++ (ys ++ zs))@.
underHeadAssocR ::
    forall {mode :: Type} {atom :: Type} (ys :: [ModeAnn mode (Form mode atom)]) (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {h :: ModeAnn mode (Form mode atom)} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m xs ->
    Deriv cf mode ge hasRule atom (h : ((xs ++ ys) ++ zs)) c ->
    Deriv cf mode ge hasRule atom (h : (xs ++ (ys ++ zs))) c
underHeadAssocR xsGe d = case ctxGeAppendAssoc @ys @zs xsGe of Refl -> d

-- | Swap two leading segments @ys@ and @xs@ before @zs@ in a derivation context.
swapPrefixDeriv ::
    forall {mode :: Type} {atom :: Type} (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m1 :: mode} {m2 :: mode} {xs :: [ModeAnn mode (Form mode atom)]} {ys :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m1 xs ->
    CtxGe ge m2 ys ->
    Deriv cf mode ge hasRule atom (ys ++ (xs ++ zs)) c ->
    Deriv cf mode ge hasRule atom (xs ++ (ys ++ zs)) c
swapPrefixDeriv xsGe ysGe d = DExch (permSwapPrefix @zs xsGe ysGe) d

-- | Swap two segments @ys@ and @xs@ after a fixed prefix @ps@.
swapAfterPrefixDeriv ::
    forall {mode :: Type} {atom :: Type} (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {mp :: mode} {m1 :: mode} {m2 :: mode} {ps :: [ModeAnn mode (Form mode atom)]} {xs :: [ModeAnn mode (Form mode atom)]} {ys :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge mp ps ->
    CtxGe ge m1 xs ->
    CtxGe ge m2 ys ->
    Deriv cf mode ge hasRule atom (ps ++ (ys ++ (xs ++ zs))) c ->
    Deriv cf mode ge hasRule atom (ps ++ (xs ++ (ys ++ zs))) c
swapAfterPrefixDeriv psGe xsGe ysGe d = DExch (ctxGePermAppendR psGe (permSwapPrefix @zs xsGe ysGe)) d

-- | Swap two segments @ys@ and @xs@ after a single head element @h@.
underHeadSwap ::
    forall {mode :: Type} {atom :: Type} (zs :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m1 :: mode} {m2 :: mode} {h :: ModeAnn mode (Form mode atom)} {xs :: [ModeAnn mode (Form mode atom)]} {ys :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge m1 xs ->
    CtxGe ge m2 ys ->
    Deriv cf mode ge hasRule atom (h : (ys ++ (xs ++ zs))) c ->
    Deriv cf mode ge hasRule atom (h : (xs ++ (ys ++ zs))) c
underHeadSwap xsGe ysGe d = DExch (PermSkip (permSwapPrefix @zs xsGe ysGe)) d

-- | Push @x@ behind @xs@ after a fixed prefix @ps@.
pushAfterPrefixDeriv ::
    forall {mode :: Type} {atom :: Type} (x :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {mp :: mode} {m1 :: mode} {ps :: [ModeAnn mode (Form mode atom)]} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge mp ps ->
    CtxGe ge m1 xs ->
    Deriv cf mode ge hasRule atom (ps ++ (x : (xs ++ ys))) c ->
    Deriv cf mode ge hasRule atom (ps ++ (xs ++ (x : ys))) c
pushAfterPrefixDeriv psGe xsGe d = DExch (ctxGePermAppendR psGe (permPullGe @x @ys xsGe)) d

-- | Pull @x@ in front of @xs@ after a fixed prefix @ps@.
pullAfterPrefixDeriv ::
    forall {mode :: Type} {atom :: Type} (x :: ModeAnn mode (Form mode atom)) (ys :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {mp :: mode} {m1 :: mode} {ps :: [ModeAnn mode (Form mode atom)]} {xs :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    CtxGe ge mp ps ->
    CtxGe ge m1 xs ->
    Deriv cf mode ge hasRule atom (ps ++ (xs ++ (x : ys))) c ->
    Deriv cf mode ge hasRule atom (ps ++ (x : (xs ++ ys))) c
pullAfterPrefixDeriv psGe xsGe d = DExch (ctxGePermAppendR psGe (permSym (permPullGe @x @ys xsGe))) d

-- | Contract @((g1 ++ x) ++ (g1 ++ y))@ down to @g1 ++ (x ++ y)@.
contractSharedPrefix ::
    forall {mode :: Type} {atom :: Type} (y :: [ModeAnn mode (Form mode atom)]) {cf :: CutFlag} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {m :: mode} {r1 :: mode} {g1 :: [ModeAnn mode (Form mode atom)]} {x :: [ModeAnn mode (Form mode atom)]} {c :: ModeAnn mode (Form mode atom)}.
    ModeTheory mode ge hasRule ->
    hasRule SRContr m ->
    CtxGe ge m g1 ->
    CtxGe ge r1 x ->
    Deriv cf mode ge hasRule atom ((g1 ++ x) ++ (g1 ++ y)) c ->
    Deriv cf mode ge hasRule atom (g1 ++ (x ++ y)) c
contractSharedPrefix mt hc g1ge xge d =
    let d1 = assocDerivR @x @(g1 ++ y) g1ge d
        d2 = swapAfterPrefixDeriv @y g1ge g1ge xge d1
     in ctxContract @(x ++ y) (ctxHasRuleFromGe mt g1ge hc) d2

{- | Admissibility of multicut for @ADJ^E@ (Pruiksma et al. 2018, Theorem 3):
given cut-free @g1 |- a_m@ and @g2 |- c_mc@ with @n = Succ k@ marked copies of
@a_m@ in @g2@ (and @SRContr in sigma(m)@ whenever @n >= 2@), produces a
cut-free derivation of @g1 ++ g2' |- c_mc@.
See Note [Multicut Admissibility for Adjoint Logic].
-}
multicutAdmissible ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {a :: Form mode atom} {m :: mode} {k :: Nat} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {g2' :: [ModeAnn mode (Form mode atom)]} {mc0 :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    WfForm ge a m ->
    Deriv CutFree mode ge hasRule atom g1 (MkModeAnn m a) ->
    DelCopies (MkModeAnn m a) (Succ k) g2 g2' ->
    MultiContr hasRule m k ->
    Deriv CutFree mode ge hasRule atom g2 (MkModeAnn mc0 c) ->
    Deriv CutFree mode ge hasRule atom (g1 ++ g2') (MkModeAnn mc0 c)
multicutAdmissible mt wa d1Init delInit mcInit d2Init =
    goD1 d1Init delInit mcInit d2Init
  where
    goD1 ::
        forall {k1 :: Nat} {g1' :: [ModeAnn mode (Form mode atom)]} {g2a :: [ModeAnn mode (Form mode atom)]} {g2a' :: [ModeAnn mode (Form mode atom)]} {mc1 :: mode} {c1 :: Form mode atom}.
        Deriv CutFree mode ge hasRule atom g1' (MkModeAnn m a) ->
        DelCopies (MkModeAnn m a) (Succ k1) g2a g2a' ->
        MultiContr hasRule m k1 ->
        Deriv CutFree mode ge hasRule atom g2a (MkModeAnn mc1 c1) ->
        Deriv CutFree mode ge hasRule atom (g1' ++ g2a') (MkModeAnn mc1 c1)
    goD1 (DExch p d1') del mc d2 =
        DExch (permAppendL p) (goD1 d1' del mc d2)
    goD1 (DWeak hw gxm d1') del mc d2 =
        let gmc = delModeGe del (derivIndependence mt d2)
         in DWeak hw (mtTrans mt gxm gmc) (goD1 d1' del mc d2)
    goD1 (DContr hc d1') del mc d2 =
        DContr hc (goD1 d1' del mc d2)
    goD1 (DOneL grm d1') del mc d2 =
        let gmc = delModeGe del (derivIndependence mt d2)
         in DOneL (mtTrans mt grm gmc) (goD1 d1' del mc d2)
    goD1 (DTensorL d1') del mc d2 =
        DTensorL (goD1 d1' del mc d2)
    goD1 (DLolliL d1a (d1b :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : h2) (MkModeAnn m a))) del mc d2 =
        underHeadAssocL @h2 @g2a' (derivIndependence mt d1a) (DLolliL d1a (goD1 d1b del mc d2))
    goD1 (DWithL1 d1') del mc d2 =
        DWithL1 (goD1 d1' del mc d2)
    goD1 (DWithL2 d1') del mc d2 =
        DWithL2 (goD1 d1' del mc d2)
    goD1 (DPlusL d1a d1b) del mc d2 =
        DPlusL (goD1 d1a del mc d2) (goD1 d1b del mc d2)
    goD1 (DZeroL grm g1ge) del _ d2 =
        let d2ge = derivIndependence mt d2
            gmc = delModeGe del d2ge
         in DZeroL (mtTrans mt grm gmc) (ctxGeAppend (ctxGeTrans mt g1ge gmc) (delCtxGe del d2ge))
    goD1 (DUpL grk d1') del mc d2 =
        DUpL grk (goD1 d1' del mc d2)
    goD1 (DDownL grk gkm d1') del mc d2 =
        let gmc = delModeGe del (derivIndependence mt d2)
         in DDownL grk (mtTrans mt gkm gmc) (goD1 d1' del mc d2)
    goD1 d1 del0 mc0' d20 = goD2 del0 mc0' d20
      where
        g1ge :: CtxGe ge m g1'
        g1ge = derivIndependence mt d1

        goD2 ::
            forall {k2 :: Nat} {g2b :: [ModeAnn mode (Form mode atom)]} {g2b' :: [ModeAnn mode (Form mode atom)]} {mc2 :: mode} {c2 :: Form mode atom}.
            DelCopies (MkModeAnn m a) (Succ k2) g2b g2b' ->
            MultiContr hasRule m k2 ->
            Deriv CutFree mode ge hasRule atom g2b (MkModeAnn mc2 c2) ->
            Deriv CutFree mode ge hasRule atom (g1' ++ g2b') (MkModeAnn mc2 c2)
        goD2 (DCDel DCNil) _ DId =
            case ctxGeAppendNilR g1ge of
                Refl -> d1
        goD2 (DCKeep del') _ DId = case del' of {}
        goD2 del mc (DExch p d2') =
            case delPerm p del of
                MkDelPermRes p' del' ->
                    DExch (ctxGePermAppendR g1ge p') (goD2 del' mc d2')
        goD2 del@(DCKeep del') mc (DWeak hw gxc d2') =
            pushFromHeadKeep g1ge del (DWeak hw gxc (goD2 del' mc d2'))
        goD2 (DCDel del') mc (DWeak hw gxc d2') =
            case mc of
                MCOne ->
                    case delZeroEq del' of
                        Refl ->
                            ctxWeaken (ctxHasRuleFromGe mt g1ge hw) (ctxGeTrans mt g1ge gxc) d2'
                MCMany hc ->
                    goD2 del' (mkMultiContr hc del') d2'
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DContr hc (d2' :: Deriv CutFree mode ge hasRule atom (hd : hd : gTail) (MkModeAnn mc2 c2))) =
            pushFromHead @ys g1ge (DContr hc (pullToHead2 @hd @hd @ys g1ge (goD2 (DCKeep (DCKeep del')) mc d2')))
        goD2 (DCDel del') _ (DContr hc d2') =
            goD2 (DCDel (DCDel del')) (MCMany hc) d2'
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DOneL grc d2') =
            pushFromHead @ys g1ge (DOneL grc (goD2 del' mc d2'))
        goD2 (DCDel del') mc (DOneL _ d2') =
            case d1 of
                DOneR ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl -> d2'
                        MCMany hc ->
                            goD2 del' (mkMultiContr hc del') d2'
        goD2 del mc (DTensorR (d2a :: Deriv CutFree mode ge hasRule atom h1 (MkModeAnn m1 a1)) (d2b :: Deriv CutFree mode ge hasRule atom h2 (MkModeAnn m1 b1))) =
            let d2aGe = derivIndependence mt d2a
             in case delSplit d2aGe del of
                    MkSplitDel (delA :: DelCopies (MkModeAnn m a) n1 h1 h1') (delB :: DelCopies (MkModeAnn m a) n2 h2 h2') eqN ->
                        case (classifyDel delA, classifyDel delB) of
                            (DZZero Refl Refl, DZZero Refl _) -> case eqN of {}
                            (DZZero Refl Refl, DZPos Refl delBP) ->
                                let resB = goD2 delBP (case eqN of Refl -> mc) d2b
                                 in swapPrefixDeriv @h2' g1ge d2aGe (DTensorR d2a resB)
                            (DZPos Refl delAP, DZZero Refl Refl) ->
                                let resA = goD2 delAP (case eqPlusZero delAP eqN of Refl -> mc) d2a
                                 in assocDerivR @h1' @h2 g1ge (DTensorR resA d2b)
                            (DZPos Refl delAP, DZPos Refl delBP) ->
                                let hc = contrFromSplitPos delAP delBP eqN mc
                                    resA = goD2 delAP (mkMultiContr hc delAP) d2a
                                    resB = goD2 delBP (mkMultiContr hc delBP) d2b
                                    g2a'Ge = delCtxGe delA d2aGe
                                 in contractSharedPrefix @h2' mt hc g1ge g2a'Ge (DTensorR resA resB)
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DTensorL (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : MkModeAnn m1 b1 : gTail) (MkModeAnn mc2 c2))) =
            pushFromHead @ys g1ge (DTensorL (pullToHead2 @(MkModeAnn m1 a1) @(MkModeAnn m1 b1) @ys g1ge (goD2 (DCKeep (DCKeep del')) mc d2')))
        goD2 (DCDel del') mc (DTensorL (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : MkModeAnn m1 b1 : gTail) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfTensor wa1 wa2, DTensorR (d1a :: Deriv CutFree mode ge hasRule atom j1 (MkModeAnn m a1)) (d1b :: Deriv CutFree mode ge hasRule atom j2 (MkModeAnn m b1))) ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2' of
                                        CtxGeCons _ (CtxGeCons gyc (restGe :: CtxGe ge mc2 rest)) ->
                                            let r1 = multicutAdmissible mt wa1 d1a (DCDel (delNone (CtxGeCons gyc restGe))) MCOne d2'
                                                d1aGe = derivIndependence mt d1a
                                                r1p = pullToHead @(MkModeAnn m b1) @rest d1aGe r1
                                             in case derivIndependence mt r1p of
                                                    CtxGeCons _ g1aRestGe ->
                                                        let r2 = multicutAdmissible mt wa2 d1b (DCDel (delNone g1aRestGe)) MCOne r1p
                                                            d1bGe = derivIndependence mt d1b
                                                         in assocDerivL @j2 @rest d1aGe (swapPrefixDeriv @rest d1aGe d1bGe r2)
                        MCMany hc ->
                            let res1 = pullToHead2 @(MkModeAnn m a1) @(MkModeAnn m b1) @g2b' g1ge (goD2 (DCKeep (DCKeep del')) (mkMultiContr hc del') d2')
                             in case derivIndependence mt res1 of
                                    CtxGeCons _ (CtxGeCons gyc tailGe) ->
                                        let r1 = multicutAdmissible mt wa1 d1a (DCDel (delNone (CtxGeCons gyc tailGe))) MCOne res1
                                            d1aGe = derivIndependence mt d1a
                                            r1p = pullToHead @(MkModeAnn m b1) @(g1' ++ g2b') d1aGe r1
                                         in case derivIndependence mt r1p of
                                                CtxGeCons _ g1aTailGe ->
                                                    let r2 = multicutAdmissible mt wa2 d1b (DCDel (delNone g1aTailGe)) MCOne r1p
                                                        d1bGe = derivIndependence mt d1b
                                                        r3 = assocDerivL @j2 @(g1' ++ g2b') d1aGe (swapPrefixDeriv @(g1' ++ g2b') d1aGe d1bGe r2)
                                                     in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r3
        goD2 del mc (DLolliR (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : g2b) (MkModeAnn m1 b1))) =
            DLolliR (pullToHead @(MkModeAnn m1 a1) @g2b' g1ge (goD2 (DCKeep del) mc d2'))
        goD2 (DCKeep del') mc (DLolliL (d2a :: Deriv CutFree mode ge hasRule atom h1 (MkModeAnn m1 a1)) (d2b :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : h2) (MkModeAnn mc2 c2))) =
            let d2aGe = derivIndependence mt d2a
             in case delSplit d2aGe del' of
                    MkSplitDel (delA :: DelCopies (MkModeAnn m a) n1 h1 h1') (delB :: DelCopies (MkModeAnn m a) n2 h2 h2') eqN ->
                        case (classifyDel delA, classifyDel delB) of
                            (DZZero Refl Refl, DZZero Refl _) -> case eqN of {}
                            (DZZero Refl Refl, DZPos Refl delBP) ->
                                let resB = goD2 (DCKeep delBP) (case eqN of Refl -> mc) d2b
                                    resBp = pullToHead @(MkModeAnn m1 b1) @h2' g1ge resB
                                    raw = DLolliL d2a resBp
                                 in pushFromHead @(h1 ++ h2') g1ge (underHeadSwap @h2' g1ge d2aGe raw)
                            (DZPos Refl delAP, DZZero Refl Refl) ->
                                let resA = goD2 delAP (case eqPlusZero delAP eqN of Refl -> mc) d2a
                                    raw = DLolliL resA d2b
                                 in pushFromHead @(h1' ++ h2) g1ge (underHeadAssocR @h1' @h2 g1ge raw)
                            (DZPos Refl delAP, DZPos Refl delBP) ->
                                let hc = contrFromSplitPos delAP delBP eqN mc
                                    resA = goD2 delAP (mkMultiContr hc delAP) d2a
                                    resB = goD2 (DCKeep delBP) (mkMultiContr hc delBP) d2b
                                    resBp = pullToHead @(MkModeAnn m1 b1) @h2' g1ge resB
                                    raw = DLolliL resA resBp
                                    g2a'Ge = delCtxGe delA d2aGe
                                    resAGe = derivIndependence mt resA
                                    r1 = pushFromHead @(g1' ++ h2') resAGe raw
                                    r2 = pushAfterPrefixDeriv @(MkModeAnn m1 (FLolli m1 a1 b1)) @h2' resAGe g1ge r1
                                    r3 = contractSharedPrefix @(MkModeAnn m1 (FLolli m1 a1 b1) : h2') mt hc g1ge g2a'Ge r2
                                 in pullAfterPrefixDeriv @(MkModeAnn m1 (FLolli m1 a1 b1)) @h2' g1ge g2a'Ge r3
        goD2 (DCDel del') mc (DLolliL (d2a :: Deriv CutFree mode ge hasRule atom h1 (MkModeAnn m1 a1)) (d2b :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : h2) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfLolli wa1 wa2, DLolliR d1') ->
                    let d2aGe = derivIndependence mt d2a
                     in case derivIndependence mt d2b of
                            CtxGeCons _ g2bGe ->
                                case delSplit d2aGe del' of
                                    MkSplitDel (delA :: DelCopies (MkModeAnn m a) n1 h1 h1') (delB :: DelCopies (MkModeAnn m a) n2 h2 h2') eqN ->
                                        case (classifyDel delA, classifyDel delB) of
                                            (DZZero Refl Refl, DZZero Refl Refl) ->
                                                let r1 = multicutAdmissible mt wa1 d2a (DCDel (delNone g1ge)) MCOne d1'
                                                    r2 = multicutAdmissible mt wa2 r1 (DCDel (delNone g2bGe)) MCOne d2b
                                                 in swapPrefixDeriv @h2 g1ge d2aGe (assocDerivR @g1' @h2 d2aGe r2)
                                            (DZZero Refl Refl, DZPos Refl delBP) ->
                                                case (eqN, mc) of
                                                    (Refl, MCMany hc) ->
                                                        let resB = goD2 (DCKeep delBP) (mkMultiContr hc delBP) d2b
                                                            resBp = pullToHead @(MkModeAnn m1 b1) @h2' g1ge resB
                                                         in case derivIndependence mt resBp of
                                                                CtxGeCons _ g1g2b'Ge ->
                                                                    let r1 = multicutAdmissible mt wa1 d2a (DCDel (delNone g1ge)) MCOne d1'
                                                                        r2 = multicutAdmissible mt wa2 r1 (DCDel (delNone g1g2b'Ge)) MCOne resBp
                                                                        r3 = assocDerivR @g1' @(g1' ++ h2') d2aGe r2
                                                                        r4 = swapPrefixDeriv @(g1' ++ h2') g1ge d2aGe r3
                                                                        r5 = swapAfterPrefixDeriv @h2' g1ge g1ge d2aGe r4
                                                                     in ctxContract @(h1 ++ h2') (ctxHasRuleFromGe mt g1ge hc) r5
                                            (DZPos Refl delAP, DZZero Refl Refl) ->
                                                case (eqPlusZero delAP eqN, mc) of
                                                    (Refl, MCMany hc) ->
                                                        let resA = goD2 delAP (mkMultiContr hc delAP) d2a
                                                            g2a'Ge = delCtxGe delA d2aGe
                                                            resAGe = derivIndependence mt resA
                                                            r1 = multicutAdmissible mt wa1 resA (DCDel (delNone g1ge)) MCOne d1'
                                                            r2 = multicutAdmissible mt wa2 r1 (DCDel (delNone g2bGe)) MCOne d2b
                                                            r3 = assocDerivR @g1' @h2 resAGe r2
                                                         in contractSharedPrefix @h2 mt hc g1ge g2a'Ge r3
                                            (DZPos Refl delAP, DZPos Refl delBP) ->
                                                case mc of
                                                    MCOne -> case eqN of {}
                                                    MCMany hc ->
                                                        let resA = goD2 delAP (mkMultiContr hc delAP) d2a
                                                            resB = goD2 (DCKeep delBP) (mkMultiContr hc delBP) d2b
                                                            resBp = pullToHead @(MkModeAnn m1 b1) @h2' g1ge resB
                                                            g2a'Ge = delCtxGe delA d2aGe
                                                            resAGe = derivIndependence mt resA
                                                         in case derivIndependence mt resBp of
                                                                CtxGeCons _ g1g2b'Ge ->
                                                                    let r1 = multicutAdmissible mt wa1 resA (DCDel (delNone g1ge)) MCOne d1'
                                                                        r2 = multicutAdmissible mt wa2 r1 (DCDel (delNone g1g2b'Ge)) MCOne resBp
                                                                        r3 = assocDerivR @g1' @(g1' ++ h2') resAGe r2
                                                                        r4 = contractSharedPrefix @(g1' ++ h2') mt hc g1ge g2a'Ge r3
                                                                        r5 = swapAfterPrefixDeriv @h2' g1ge g1ge g2a'Ge r4
                                                                     in ctxContract @(h1' ++ h2') (ctxHasRuleFromGe mt g1ge hc) r5
        goD2 del mc (DWithR d2a d2b) =
            DWithR (goD2 del mc d2a) (goD2 del mc d2b)
        goD2 del@(DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DWithL1 (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : gTail) (MkModeAnn mc2 c2))) =
            pushFromHeadKeep g1ge del (DWithL1 (pullToHead @(MkModeAnn m1 a1) @ys g1ge (goD2 (DCKeep del') mc d2')))
        goD2 (DCDel del') mc (DWithL1 (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : gTail) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfWith wa1 _, DWithR d1a _) ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2' of
                                        CtxGeCons _ restGe ->
                                            multicutAdmissible mt wa1 d1a (DCDel (delNone restGe)) MCOne d2'
                        MCMany hc ->
                            let res = pullToHead @(MkModeAnn m1 a1) @g2b' g1ge (goD2 (DCKeep del') (mkMultiContr hc del') d2')
                             in case derivIndependence mt res of
                                    CtxGeCons _ tailGe ->
                                        let r1 = multicutAdmissible mt wa1 d1a (DCDel (delNone tailGe)) MCOne res
                                         in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r1
        goD2 del@(DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DWithL2 (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : gTail) (MkModeAnn mc2 c2))) =
            pushFromHeadKeep g1ge del (DWithL2 (pullToHead @(MkModeAnn m1 b1) @ys g1ge (goD2 (DCKeep del') mc d2')))
        goD2 (DCDel del') mc (DWithL2 (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : gTail) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfWith _ wa2, DWithR _ d1b) ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2' of
                                        CtxGeCons _ restGe ->
                                            multicutAdmissible mt wa2 d1b (DCDel (delNone restGe)) MCOne d2'
                        MCMany hc ->
                            let res = pullToHead @(MkModeAnn m1 b1) @g2b' g1ge (goD2 (DCKeep del') (mkMultiContr hc del') d2')
                             in case derivIndependence mt res of
                                    CtxGeCons _ tailGe ->
                                        let r1 = multicutAdmissible mt wa2 d1b (DCDel (delNone tailGe)) MCOne res
                                         in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r1
        goD2 del mc (DPlusR1 d2') = DPlusR1 (goD2 del mc d2')
        goD2 del mc (DPlusR2 d2') = DPlusR2 (goD2 del mc d2')
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DPlusL (d2a :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : gTail) (MkModeAnn mc2 c2)) (d2b :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : gTail) (MkModeAnn mc2 c2))) =
            let ra = pullToHead @(MkModeAnn m1 a1) @ys g1ge (goD2 (DCKeep del') mc d2a)
                rb = pullToHead @(MkModeAnn m1 b1) @ys g1ge (goD2 (DCKeep del') mc d2b)
             in pushFromHead @ys g1ge (DPlusL ra rb)
        goD2 (DCDel del') mc (DPlusL (d2a :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : gTail) (MkModeAnn mc2 c2)) (d2b :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 b1 : gTail) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfPlus wa1 _, DPlusR1 d1a) ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2a of
                                        CtxGeCons _ restGe ->
                                            multicutAdmissible mt wa1 d1a (DCDel (delNone restGe)) MCOne d2a
                        MCMany hc ->
                            let res = pullToHead @(MkModeAnn m1 a1) @g2b' g1ge (goD2 (DCKeep del') (mkMultiContr hc del') d2a)
                             in case derivIndependence mt res of
                                    CtxGeCons _ tailGe ->
                                        let r1 = multicutAdmissible mt wa1 d1a (DCDel (delNone tailGe)) MCOne res
                                         in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r1
                (WfPlus _ wa2, DPlusR2 d1b) ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2b of
                                        CtxGeCons _ restGe ->
                                            multicutAdmissible mt wa2 d1b (DCDel (delNone restGe)) MCOne d2b
                        MCMany hc ->
                            let res = pullToHead @(MkModeAnn m1 b1) @g2b' g1ge (goD2 (DCKeep del') (mkMultiContr hc del') d2b)
                             in case derivIndependence mt res of
                                    CtxGeCons _ tailGe ->
                                        let r1 = multicutAdmissible mt wa2 d1b (DCDel (delNone tailGe)) MCOne res
                                         in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r1
        goD2 del _ (DTopR g2ge) =
            let gmr = delModeGe del g2ge
             in DTopR (ctxGeAppend (ctxGeTrans mt g1ge gmr) (delCtxGe del g2ge))
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) _ (DZeroL grc g2ge) =
            let gmc = delModeGe del' g2ge
             in pushFromHead @ys g1ge (DZeroL grc (ctxGeAppend (ctxGeTrans mt g1ge gmc) (delCtxGe del' g2ge)))
        goD2 del mc (DUpR grk g2ge d2') =
            let gmr = delModeGe del g2ge
             in DUpR grk (ctxGeAppend (ctxGeTrans mt g1ge gmr) (delCtxGe del g2ge)) (goD2 del mc d2')
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DUpL grk (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn ku a1 : gTail) (MkModeAnn mc2 c2))) =
            pushFromHead @ys g1ge (DUpL grk (pullToHead @(MkModeAnn ku a1) @ys g1ge (goD2 (DCKeep del') mc d2')))
        goD2 (DCDel del') mc (DUpL _ (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn ku a1 : gTail) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfUp _ wa1, DUpR _ _ d1') ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2' of
                                        CtxGeCons _ restGe ->
                                            multicutAdmissible mt wa1 d1' (DCDel (delNone restGe)) MCOne d2'
                        MCMany hc ->
                            let res = pullToHead @(MkModeAnn ku a1) @g2b' g1ge (goD2 (DCKeep del') (mkMultiContr hc del') d2')
                             in case derivIndependence mt res of
                                    CtxGeCons _ tailGe ->
                                        let r1 = multicutAdmissible mt wa1 d1' (DCDel (delNone tailGe)) MCOne res
                                         in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r1
        goD2 del mc (DDownR grk d2') =
            DDownR grk (goD2 del mc d2')
        goD2 (DCKeep (del' :: DelCopies (MkModeAnn m a) (Succ k2) gTail ys)) mc (DDownL grk gkc (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : gTail) (MkModeAnn mc2 c2))) =
            pushFromHead @ys g1ge (DDownL grk gkc (pullToHead @(MkModeAnn m1 a1) @ys g1ge (goD2 (DCKeep del') mc d2')))
        goD2 (DCDel del') mc (DDownL _ _ (d2' :: Deriv CutFree mode ge hasRule atom (MkModeAnn m1 a1 : gTail) (MkModeAnn mc2 c2))) =
            case (wa, d1) of
                (WfDown _ wa1, DDownR _ d1') ->
                    case mc of
                        MCOne ->
                            case delZeroEq del' of
                                Refl ->
                                    case derivIndependence mt d2' of
                                        CtxGeCons _ restGe ->
                                            multicutAdmissible mt wa1 d1' (DCDel (delNone restGe)) MCOne d2'
                        MCMany hc ->
                            let res = pullToHead @(MkModeAnn m1 a1) @g2b' g1ge (goD2 (DCKeep del') (mkMultiContr hc del') d2')
                             in case derivIndependence mt res of
                                    CtxGeCons _ tailGe ->
                                        let r1 = multicutAdmissible mt wa1 d1' (DCDel (delNone tailGe)) MCOne res
                                         in ctxContract @g2b' (ctxHasRuleFromGe mt g1ge hc) r1

-- | Single-formula cut admissibility (the @n = 1@ instance of 'multicutAdmissible').
cutAdmissible ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {a :: Form mode atom} {m :: mode} {g1 :: [ModeAnn mode (Form mode atom)]} {g2 :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    WfForm ge a m ->
    Deriv CutFree mode ge hasRule atom g1 (MkModeAnn m a) ->
    Deriv CutFree mode ge hasRule atom (MkModeAnn m a : g2) (MkModeAnn mc c) ->
    Deriv CutFree mode ge hasRule atom (g1 ++ g2) (MkModeAnn mc c)
cutAdmissible mt wa d1 d2 =
    case derivIndependence mt d2 of
        CtxGeCons _ g2ge ->
            multicutAdmissible mt wa d1 (DCDel (delNone g2ge)) MCOne d2

-- | Cut elimination for @ADJ^E@ (Pruiksma et al. 2018, Theorem 4).
cutElim ::
    forall {mode :: Type} {ge :: mode -> mode -> Type} {hasRule :: StructRule -> mode -> Type} {atom :: Type} {gamma :: [ModeAnn mode (Form mode atom)]} {mc :: mode} {c :: Form mode atom}.
    ModeTheory mode ge hasRule ->
    Deriv WithCut mode ge hasRule atom gamma (MkModeAnn mc c) ->
    Deriv CutFree mode ge hasRule atom gamma (MkModeAnn mc c)
cutElim _ DId = DId
cutElim mt (DExch p d) = DExch p (cutElim mt d)
cutElim mt (DWeak hw gac d) = DWeak hw gac (cutElim mt d)
cutElim mt (DContr hc d) = DContr hc (cutElim mt d)
cutElim mt (DCut wa d1 d2) = cutAdmissible mt wa (cutElim mt d1) (cutElim mt d2)
cutElim _ DOneR = DOneR
cutElim mt (DOneL gmc d) = DOneL gmc (cutElim mt d)
cutElim mt (DTensorR d1 d2) = DTensorR (cutElim mt d1) (cutElim mt d2)
cutElim mt (DTensorL d) = DTensorL (cutElim mt d)
cutElim mt (DLolliR d) = DLolliR (cutElim mt d)
cutElim mt (DLolliL d1 d2) = DLolliL (cutElim mt d1) (cutElim mt d2)
cutElim mt (DWithR d1 d2) = DWithR (cutElim mt d1) (cutElim mt d2)
cutElim mt (DWithL1 d) = DWithL1 (cutElim mt d)
cutElim mt (DWithL2 d) = DWithL2 (cutElim mt d)
cutElim mt (DPlusR1 d) = DPlusR1 (cutElim mt d)
cutElim mt (DPlusR2 d) = DPlusR2 (cutElim mt d)
cutElim mt (DPlusL d1 d2) = DPlusL (cutElim mt d1) (cutElim mt d2)
cutElim _ (DTopR gge) = DTopR gge
cutElim _ (DZeroL gmc gge) = DZeroL gmc gge
cutElim mt (DUpR gmk gge d) = DUpR gmk gge (cutElim mt d)
cutElim mt (DUpL gmk d) = DUpL gmk (cutElim mt d)
cutElim mt (DDownR gmk d) = DDownR gmk (cutElim mt d)
cutElim mt (DDownL gmk gkc d) = DDownL gmk gkc (cutElim mt d)

-- ---------------------------------------------------------------------------
-- 7. Derived linear exponential (!A) in LNL mode theory
-- ---------------------------------------------------------------------------

-- | Linear exponential @Bang A = down^U_L (up^U_L A)@ in 'lnlModeTheory'.
bangF :: forall {atom :: Type}. Form LNLMode atom -> Form LNLMode atom
bangF a = FDown ModeU ModeL (FUp ModeU ModeL a)

-- | Well-formedness of 'bangF' on any well-formed linear proposition.
wfBang ::
    forall {atom :: Type} {a :: Form LNLMode atom}.
    WfForm LNLGe a ModeL ->
    WfForm LNLGe (bangF a) ModeL
wfBang wa = WfDown LNLGeUL (WfUp LNLGeUL wa)

-- | Lift a list of linear propositions to unrestricted mode via @up^U_L@.
mapUp :: forall {atom :: Type}. [Form LNLMode atom] -> [ModeAnn LNLMode (Form LNLMode atom)]
mapUp [] = []
mapUp (a : xs) = MkModeAnn ModeU (FUp ModeU ModeL a) : mapUp xs

-- | Apply 'bangF' pointwise to a list of linear propositions (@!Gamma@).
mapBang :: forall {atom :: Type}. [Form LNLMode atom] -> [ModeAnn LNLMode (Form LNLMode atom)]
mapBang [] = []
mapBang (a : xs) = MkModeAnn ModeL (bangF a) : mapBang xs

-- | Every formula in @mapUp gamma@ has mode @ModeU >= ModeU@.
mapUpCtxGe ::
    forall {atom :: Type}.
    foreach (gamma :: [Form LNLMode atom]) ->
    CtxGe LNLGe ModeU (mapUp gamma)
mapUpCtxGe [] = CtxGeNil
mapUpCtxGe (_ : xs) = CtxGeCons LNLGeRefl (mapUpCtxGe xs)

-- | Derived dereliction rule: from @a_L : g |- c_L@ derive @(!a)_L : g |- c_L@.
bangDereliction ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LNLMode atom} {g :: [ModeAnn LNLMode (Form LNLMode atom)]} {c :: Form LNLMode atom}.
    Deriv cf LNLMode LNLGe LNLHasRule atom (MkModeAnn ModeL a : g) (MkModeAnn ModeL c) ->
    Deriv cf LNLMode LNLGe LNLHasRule atom (MkModeAnn ModeL (bangF a) : g) (MkModeAnn ModeL c)
bangDereliction d =
    DDownL LNLGeUL LNLGeRefl (DUpL LNLGeUL d)

-- | Comonad counit for linear exponential: @[(!a)_L] |- a_L@.
bangCounit ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LNLMode atom}.
    WfForm LNLGe a ModeL ->
    Deriv cf LNLMode LNLGe LNLHasRule atom '[MkModeAnn ModeL (bangF a)] (MkModeAnn ModeL a)
bangCounit wa = shiftCounit lnlModeTheory LNLGeUL wa

-- | Derived weakening rule for linear exponential: from @g |- c_L@ derive @(!a)_L : g |- c_L@.
bangWeak ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LNLMode atom} {g :: [ModeAnn LNLMode (Form LNLMode atom)]} {c :: Form LNLMode atom}.
    Deriv cf LNLMode LNLGe LNLHasRule atom g (MkModeAnn ModeL c) ->
    Deriv cf LNLMode LNLGe LNLHasRule atom (MkModeAnn ModeL (bangF a) : g) (MkModeAnn ModeL c)
bangWeak d =
    DDownL LNLGeUL LNLGeRefl (DWeak LNLWeakU LNLGeUL d)

-- | Derived contraction rule for linear exponential: from @(!a)_L : (!a)_L : g |- c_L@ derive @(!a)_L : g |- c_L@.
bangContr ::
    forall {atom :: Type} {a :: Form LNLMode atom} {g :: [ModeAnn LNLMode (Form LNLMode atom)]} {c :: Form LNLMode atom}.
    Deriv CutFree LNLMode LNLGe LNLHasRule atom (MkModeAnn ModeL (bangF a) : MkModeAnn ModeL (bangF a) : g) (MkModeAnn ModeL c) ->
    Deriv CutFree LNLMode LNLGe LNLHasRule atom (MkModeAnn ModeL (bangF a) : g) (MkModeAnn ModeL c)
bangContr d =
    case derivIndependence lnlModeTheory d of
        CtxGeCons _ (CtxGeCons _ gge) ->
            let dUnboxed = invertDownL lnlModeTheory LNLGeUL (UDUnbox (UDUnbox (unboxNone gge))) d
             in DDownL LNLGeUL LNLGeRefl (DContr LNLContrU dUnboxed)

-- | Comonad comultiplication (digging) for linear exponential: @[(!a)_L] |- (!!a)_L@.
bangDigging ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LNLMode atom}.
    WfForm LNLGe a ModeL ->
    Deriv cf LNLMode LNLGe LNLHasRule atom '[MkModeAnn ModeL (bangF a)] (MkModeAnn ModeL (bangF (bangF a)))
bangDigging wa =
    DDownL
        LNLGeUL
        LNLGeRefl
        ( DDownR
            LNLGeUL
            ( DUpR
                LNLGeUL
                (CtxGeCons LNLGeRefl CtxGeNil)
                ( DDownR
                    LNLGeUL
                    ( DUpR
                        LNLGeUL
                        (CtxGeCons LNLGeRefl CtxGeNil)
                        (DUpL LNLGeUL (idExpand lnlModeTheory wa))
                    )
                )
            )
        )

-- | Linear exponential deletion: @[(!a)_L] |- 1_L@.
bangDeletion ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LNLMode atom}.
    Deriv cf LNLMode LNLGe LNLHasRule atom '[MkModeAnn ModeL (bangF a)] (MkModeAnn ModeL (FOne ModeL))
bangDeletion = bangWeak DOneR

-- | Linear exponential duplication: @[(!a)_L] |- (!a * !a)_L@.
bangDuplication ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LNLMode atom}.
    WfForm LNLGe a ModeL ->
    Deriv cf LNLMode LNLGe LNLHasRule atom '[MkModeAnn ModeL (bangF a)] (MkModeAnn ModeL (FTensor ModeL (bangF a) (bangF a)))
bangDuplication wa =
    let dUp = DDownR LNLGeUL (idExpand lnlModeTheory (WfUp LNLGeUL wa))
     in DDownL LNLGeUL LNLGeRefl (DContr LNLContrU (DTensorR dUp dUp))

-- | Unbox every @bangF@ in a @mapBang@ prefix using cut-free 'invertDownLHead'.
unboxBangCtx ::
    forall {atom :: Type} {pre :: [ModeAnn LNLMode (Form LNLMode atom)]} {mc :: LNLMode} {c :: Form LNLMode atom}.
    foreach (gamma :: [Form LNLMode atom]) ->
    CtxGe LNLGe ModeU pre ->
    Deriv CutFree LNLMode LNLGe LNLHasRule atom (pre ++ mapBang gamma) (MkModeAnn mc c) ->
    Deriv CutFree LNLMode LNLGe LNLHasRule atom (pre ++ mapUp gamma) (MkModeAnn mc c)
unboxBangCtx [] _ d = d
unboxBangCtx (x : xs) preGe d =
    let dHead = pullToHead @(MkModeAnn ModeL (bangF x)) @(mapBang xs) preGe d
        dUn = invertDownLHead lnlModeTheory LNLGeUL dHead
        dNext = unboxBangCtx xs (CtxGeCons LNLGeRefl preGe) dUn
     in pushFromHead @(mapUp xs) preGe dNext

-- | Wrap every @FUp ModeU ModeL@ in a @mapUp@ prefix back into @bangF@.
wrapBangCtx ::
    forall {cf :: CutFlag} {atom :: Type} {pre :: [ModeAnn LNLMode (Form LNLMode atom)]} {c :: Form LNLMode atom}.
    foreach (gamma :: [Form LNLMode atom]) ->
    CtxGe LNLGe ModeL pre ->
    Deriv cf LNLMode LNLGe LNLHasRule atom (pre ++ mapUp gamma) (MkModeAnn ModeL c) ->
    Deriv cf LNLMode LNLGe LNLHasRule atom (pre ++ mapBang gamma) (MkModeAnn ModeL c)
wrapBangCtx [] _ d = d
wrapBangCtx (x : xs) preGe d =
    let dHead = pullToHead @(MkModeAnn ModeU (FUp ModeU ModeL x)) @(mapUp xs) preGe d
        dWrapped = DDownL LNLGeUL LNLGeRefl dHead
        dNext = wrapBangCtx xs (CtxGeCons LNLGeRefl preGe) dWrapped
     in pushFromHead @(mapBang xs) preGe dNext

{- | Derived linear logic promotion rule in 'lnlModeTheory':
from @!gamma |- a_L@ derive @!gamma |- (!a)_L@ (cut-free).
-}
bangPromotion ::
    forall {atom :: Type} {a :: Form LNLMode atom}.
    foreach (gamma :: [Form LNLMode atom]) ->
    Deriv CutFree LNLMode LNLGe LNLHasRule atom (mapBang gamma) (MkModeAnn ModeL a) ->
    Deriv CutFree LNLMode LNLGe LNLHasRule atom (mapBang gamma) (MkModeAnn ModeL (bangF a))
bangPromotion gamma d =
    let dUnboxed = unboxBangCtx gamma CtxGeNil d
        dPromoted = DDownR LNLGeUL (DUpR LNLGeUL (mapUpCtxGe gamma) dUnboxed)
     in wrapBangCtx gamma CtxGeNil dPromoted

-- ---------------------------------------------------------------------------
-- 8. Derived lax monad (Lax A) in lax mode theory
-- ---------------------------------------------------------------------------

-- | Lax modality @Lax A = up^T_X (down^T_X A)@ in 'laxModeTheory'.
laxF :: forall {atom :: Type}. Form LaxMode atom -> Form LaxMode atom
laxF a = FUp LaxT LaxX (FDown LaxT LaxX a)

-- | Well-formedness of 'laxF' on any well-formed truth proposition.
wfLax ::
    forall {atom :: Type} {a :: Form LaxMode atom}.
    WfForm LaxGe a LaxT ->
    WfForm LaxGe (laxF a) LaxT
wfLax wa = WfUp LaxGeTX (WfDown LaxGeTX wa)

-- | Monad unit (return) for lax logic: @[a_T] |- (Lax a)_T@.
laxReturn ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LaxMode atom}.
    WfForm LaxGe a LaxT ->
    Deriv cf LaxMode LaxGe LaxHasRule atom '[MkModeAnn LaxT a] (MkModeAnn LaxT (laxF a))
laxReturn wa = shiftUnit laxModeTheory LaxGeTX wa

-- | Functoriality (fmap) for lax logic: from @[a_T] |- b_T@ derive @[(Lax a)_T] |- (Lax b)_T@.
laxFmap ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LaxMode atom} {b :: Form LaxMode atom}.
    Deriv cf LaxMode LaxGe LaxHasRule atom '[MkModeAnn LaxT a] (MkModeAnn LaxT b) ->
    Deriv cf LaxMode LaxGe LaxHasRule atom '[MkModeAnn LaxT (laxF a)] (MkModeAnn LaxT (laxF b))
laxFmap d =
    DUpR
        LaxGeTX
        (CtxGeCons LaxGeRefl CtxGeNil)
        (DUpL LaxGeTX (DDownL LaxGeTX LaxGeRefl (DDownR LaxGeTX d)))

-- | Monad multiplication (join) for lax logic: @[(Lax (Lax a))_T] |- (Lax a)_T@.
laxJoin ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LaxMode atom}.
    WfForm LaxGe a LaxT ->
    Deriv cf LaxMode LaxGe LaxHasRule atom '[MkModeAnn LaxT (laxF (laxF a))] (MkModeAnn LaxT (laxF a))
laxJoin wa =
    DUpR
        LaxGeTX
        (CtxGeCons LaxGeRefl CtxGeNil)
        ( DUpL
            LaxGeTX
            ( DDownL
                LaxGeTX
                LaxGeRefl
                ( DUpL
                    LaxGeTX
                    ( DDownL
                        LaxGeTX
                        LaxGeRefl
                        (DDownR LaxGeTX (idExpand laxModeTheory wa))
                    )
                )
            )
        )

-- | Tensorial strength for the lax monad: @[(a * Lax b)_T] |- (Lax (a * b))_T@.
laxStrength ::
    forall {cf :: CutFlag} {atom :: Type} {a :: Form LaxMode atom} {b :: Form LaxMode atom}.
    WfForm LaxGe a LaxT ->
    WfForm LaxGe b LaxT ->
    Deriv cf LaxMode LaxGe LaxHasRule atom '[MkModeAnn LaxT (FTensor LaxT a (laxF b))] (MkModeAnn LaxT (laxF (FTensor LaxT a b)))
laxStrength wa wb =
    DTensorL
        ( DUpR
            LaxGeTX
            (CtxGeCons LaxGeRefl (CtxGeCons LaxGeRefl CtxGeNil))
            ( DExch
                PermSwap
                ( DUpL
                    LaxGeTX
                    ( DDownL
                        LaxGeTX
                        LaxGeRefl
                        ( DDownR
                            LaxGeTX
                            ( DExch
                                PermSwap
                                (DTensorR (idExpand laxModeTheory wa) (idExpand laxModeTheory wb))
                            )
                        )
                    )
                )
            )
        )

-- | Contextual monadic bind for lax logic: from @a_T : g |- (Lax b)_T@ derive @(Lax a)_T : g |- (Lax b)_T@.
laxBind ::
    forall {atom :: Type} {a :: Form LaxMode atom} {b :: Form LaxMode atom} {g :: [ModeAnn LaxMode (Form LaxMode atom)]}.
    Deriv CutFree LaxMode LaxGe LaxHasRule atom (MkModeAnn LaxT a : g) (MkModeAnn LaxT (laxF b)) ->
    Deriv CutFree LaxMode LaxGe LaxHasRule atom (MkModeAnn LaxT (laxF a) : g) (MkModeAnn LaxT (laxF b))
laxBind d =
    case derivIndependence laxModeTheory d of
        CtxGeCons _ gge ->
            DUpR
                LaxGeTX
                (CtxGeCons LaxGeRefl gge)
                ( DUpL
                    LaxGeTX
                    (DDownL LaxGeTX LaxGeRefl (invertUpR laxModeTheory LaxGeTX d))
                )

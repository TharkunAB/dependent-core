{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Wall -Werror -Werror=incomplete-patterns #-}

{- | Slice 13d measurement trial: general weakenings ('Wk', 'WkOk') and
kernel-level substitution lists ('KernelSubOk') for the kind judgments
('WfKind' and 'HasKind') of the main kernel, with exact line-count
measurements against "DHCore.Dep.Weaken", "DHCore.Dep.Subst", and
"DHCore.Dep.AppendixC.VecSubst".

See Note [Slice 13d measurement trial: Wk and SubOk for kinds].
-}
module DHCore.Dep.KindSubstTrial (
    -- * Kernel-level substitution lists (all eight Hit forms)
    KernelSubOk (..),
    ksubOkLen,
    subOkToKernel,

    -- * Weakening WfKind and HasKind along WkOk and WkExt
    kernelWfKindWkOk,
    kernelHasKindWkOk,
    kernelWfKindWkExt,
    kernelHasKindWkExt,

    -- * Substituting WfKind and HasKind along KernelSubOk
    kernelWfKindWkBlock,
    kernelHasKindWkBlock,
    kernelWfKindSubOk,
    kernelHasKindSubOk,
    kernelWfKindSubOk0,
    kernelHasKindSubOk0,

    -- * Single-entry bridge with AppendixC.VecSubst
    kernelSubSingleToVec,
    vecSingleToKernelSub,
) where

import DHCore.Dep.AppendixC.VecSubst (SubItem (..), VecSubstOk (..))
import DHCore.Dep.Logical.NbE (SubList (..), lenEntries (..), shiftEN (..), shiftRArgN (..))
import DHCore.Dep.Logical.SubAction (
    actEntryAt (..),
    actKindAt (..),
    actTyAt (..),
    lenSL (..),
    shiftKindAtN (..),
    shiftTyAtN (..),
 )
import DHCore.Dep.Logical.Subst (
    SubOk (..),
    actPreOff (..),
    actPreOffNilSucc,
    actPreOffNilZero,
    actPreSnoc,
    actPreStep,
    appendSnoc,
    buildSubUnderPre,
    ctxAppend (..),
    ctxAppendNil,
    insertPre,
    lenActPre,
    lenSnoc,
    snocEntry (..),
 )
import DHCore.Dep.Logical.Wk (Wk (..), WkExt (..), WkOk (..), wkExtOk, wkKindAt (..), wkTyAt (..))
import DHCore.Dep.Logical.WkTyping (kindWkOk, wfKindWkOk)
import DHCore.Dep.Sig (Is (..), Sig)
import DHCore.Dep.Subst (Hit, kindSubst, wfKindSubst)
import DHCore.Dep.Syntax (Expr, Kind, RArg, Ty)
import DHCore.Dep.Typing (Entry (..), HasKind, WfKind)
import DHCore.Dep.Weaken (kindWk, wfKindWk)
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Slice 13d measurement trial: Wk and SubOk for kinds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
PLAN.md (Slice 13d) asks for a measurement trial of 'Wk' and 'SubOk' for
kinds in the main kernel, together with a line count of what
"DHCore.Dep.Weaken", "DHCore.Dep.Subst", and
"DHCore.Dep.AppendixC.VecSubst" could drop, before deciding whether to
migrate the main kernel.

This trial module adds zero edits to any existing kernel module and
implements:

  * 'KernelSubOk': a kernel-level typed substitution list that accepts all
    eight constructors of "DHCore.Dep.Subst".'Hit' (including 'HitSizeOrd'
    and 'HitSizeSub'), without the 'LogicalTypeHit' requirement of 'SubOk'.
  * Weakening of 'WfKind' and 'HasKind' along arbitrary 'WkOk' and 'WkExt'
    ('kernelWfKindWkOk', 'kernelHasKindWkOk', 'kernelWfKindWkExt',
    'kernelHasKindWkExt').
  * Iterated substitution of 'WfKind' and 'HasKind' under an arbitrary prefix
    @pre@ along 'KernelSubOk' ('kernelWfKindSubOk', 'kernelHasKindSubOk') and
    at empty prefix ('kernelWfKindSubOk0', 'kernelHasKindSubOk0').
  * Single-entry round-trip bridge with 'VecSubstOk' at empty target
    ('kernelSubSingleToVec', 'vecSingleToKernelSub').

Audited line-count measurement (at branch base @52486ea@):

  1. "DHCore.Dep.Weaken" (2,510 lines at @52486ea@; end-weakening block removed
     at @b6682ae@, 2,557 -> 1,938 lines):
     * Single-insert kind weakening ('wfKindWk' + 'kindWk', lines 132-252):
       121 lines. Droppable: 0 lines. 'wfKindWk' and 'kindWk' are mutually
       recursive with 'kcoWk', 'coWk', 'rcoWk', and 'tyWk' (lines 253-1904),
       and 'WkChain' / 'wfKindWkOk' / 'kindWkOk' fold those single-insert
       lemmas rather than replacing them.
     * End-weakening block ('ScopedCtx', 'snocCtx', 'insertAtEnd',
       'snocStep', 619 lines at @b6682ae@): replaced by 'WkOk' / 'WkExt' +
       'stepWkOk' + 'stepUniqueAgree' in "DHCore.Dep.Indexed.Reduce.Lift" and
       "DHCore.Dep.Step".
  2. "DHCore.Dep.Subst" (2,882 lines total):
     * Single-variable kind substitution ('wfKindSubst' + 'kindSubst' +
       'kargsSubst', lines 325-583): 259 lines. Droppable: 0 lines. These are
       mutually recursive with 'kcoSubst', 'coSubst', 'rcoSubst', and
       'tySubst' (lines 584-2882), and 'KernelSubOk' folds 'wfKindSubst' and
       'kindSubst' rather than replacing them.
  3. "DHCore.Dep.AppendixC.VecSubst" (1,037 lines total):
     * Iterated substitution core ('SubItem' through 'vecSubstStep0', lines
       186-819): 634 lines (roughly 115 kind-specific lines plus 235 lines of
       shared telescope arithmetic and lifting plumbing, and 284 lines for
       the other five judgments).
     * Structural mismatch: 'VecSubstOk' substitutes a source-order middle
       telescope @delta@ inside @appendCtx loc (extendTeleCtx g delta)@
       without shifting the ambient context @g@, whereas 'KernelSubOk'
       substitutes an entire innermost-first context @g@ into @gt@ and shifts
       by @lenEntries gt@ at 'KSONil'. Replacing 'VecSubstOk' with
       'KernelSubOk' would require either shifting the ambient tail or adding
       an ambient-tail parameter to 'KernelSubOk'.
     * Droppable in 'VecSubst.hs': 0 lines for kind-only substitution alone;
       up to ~400-600 lines only if all seven Appendix C judgments migrate to
       an ambient-tail variant of 'KernelSubOk'.
  4. Size of this trial module: 366 lines (with imports and documentation).

Recommendation (QUESTION for Slice 13d):
  * Keep single-insert "DHCore.Dep.Weaken" (lines 1-1904) and single-variable
    "DHCore.Dep.Subst" as the load-bearing mutual recursion base.
  * Keep "DHCore.Dep.AppendixC.VecSubst" as is unless Appendix C adopts an
    ambient-tail substitution list.
  * The one clear net line reduction (~500-600 lines) is replacing the
    'ScopedCtx' / 'snocCtx' end-weakening block in "DHCore.Dep.Weaken"
    (lines 1905-2510) with 'WkOk' / 'WkExt' in a dedicated cleanup slice.
-}

-- ---------------------------------------------------------------------------
-- 1. Kernel-level substitution lists
-- ---------------------------------------------------------------------------

-- | Typed kernel substitution list covering all eight 'Hit' forms.
type KernelSubOk :: Sig -> List Entry -> SubList -> List Entry -> Type
data KernelSubOk sig gt sl g where
    KSONil :: KernelSubOk sig gt SLNil []
    KSOCons ::
        KernelSubOk sig gt rest g ->
        Hit sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) ->
        KernelSubOk sig gt (SLCons k0 e0 rest) (en : g)

-- | The length of a kernel substitution list matches its source context.
ksubOkLen ::
    foreach (sig :: Sig) (gt :: List Entry) (sl :: SubList) (g :: List Entry) ->
    KernelSubOk sig gt sl g ->
    lenSL sl :~: lenEntries g
ksubOkLen _ _ SLNil [] KSONil = Refl
ksubOkLen sig gt (SLCons _ _ rest) (_ : g) (KSOCons kso _) =
    case ksubOkLen sig gt rest g kso of Refl -> Refl

-- | Every logical 'SubOk' forgets its logical kind witness to a 'KernelSubOk'.
subOkToKernel ::
    foreach (sig :: Sig) (gt :: List Entry) (sl :: SubList) (g :: List Entry) ->
    SubOk sig gt sl g ->
    KernelSubOk sig gt sl g
subOkToKernel _ _ SLNil [] SONil = KSONil
subOkToKernel sig gt (SLCons _ _ rest) (_ : g) (SOCons so hit _) =
    KSOCons (subOkToKernel sig gt rest g so) hit

-- ---------------------------------------------------------------------------
-- 2. Weakening WfKind and HasKind along WkOk and WkExt
-- ---------------------------------------------------------------------------

-- | Weaken 'WfKind' along any general weakening 'WkOk'.
kernelWfKindWkOk ::
    foreach (sig :: Sig) (w :: Wk) (g' :: List Entry) (g :: List Entry) (k :: Kind) ->
    WkOk w g' g ->
    WfKind sig g k ->
    WfKind sig g' (wkKindAt w Zero k)
kernelWfKindWkOk sig w _ g k wo = wfKindWkOk sig w g k wo

-- | Weaken 'HasKind' along any general weakening 'WkOk'.
kernelHasKindWkOk ::
    forall k.
    foreach (sig :: Sig) (w :: Wk) (g' :: List Entry) (g :: List Entry) (t :: Ty) ->
    WkOk w g' g ->
    HasKind sig g t k ->
    HasKind sig g' (wkTyAt w Zero t) (wkKindAt w Zero k)
kernelHasKindWkOk sig w _ g t wo = kindWkOk sig w g t wo

-- | Weaken 'WfKind' along a context extension 'WkExt'.
kernelWfKindWkExt ::
    foreach (sig :: Sig) (w :: Wk) (g' :: List Entry) (g :: List Entry) (k :: Kind) ->
    WkExt w g' g ->
    WfKind sig g k ->
    WfKind sig g' (wkKindAt w Zero k)
kernelWfKindWkExt sig w g' g k we = kernelWfKindWkOk sig w g' g k (wkExtOk we)

-- | Weaken 'HasKind' along a context extension 'WkExt'.
kernelHasKindWkExt ::
    forall k.
    foreach (sig :: Sig) (w :: Wk) (g' :: List Entry) (g :: List Entry) (t :: Ty) ->
    WkExt w g' g ->
    HasKind sig g t k ->
    HasKind sig g' (wkTyAt w Zero t) (wkKindAt w Zero k)
kernelHasKindWkExt sig w g' g t we = kernelHasKindWkOk sig w g' g t (wkExtOk we)

-- ---------------------------------------------------------------------------
-- 3. Substituting WfKind and HasKind along KernelSubOk
-- ---------------------------------------------------------------------------

-- | Weaken 'WfKind' by a whole target context @gt@ below a prefix @pre@.
kernelWfKindWkBlock ::
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (k :: Kind) ->
    WfKind sig pre k ->
    WfKind sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftKindAtN (lenEntries gt) (lenEntries pre) k)
kernelWfKindWkBlock _ [] pre _ d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
kernelWfKindWkBlock sig (x : gt) pre k d =
    let d1 = kernelWfKindWkBlock sig gt pre k d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl ->
                    wfKindWk
                        sig
                        (lenEntries pre)
                        (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt)
                        (shiftKindAtN (lenEntries gt) (lenEntries pre) k)
                        (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt)
                        d1

-- | Weaken 'HasKind' by a whole target context @gt@ below a prefix @pre@.
kernelHasKindWkBlock ::
    forall k.
    foreach (sig :: Sig) (gt :: List Entry) (pre :: List Entry) (t :: Ty) ->
    HasKind sig pre t k ->
    HasKind sig (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt) (shiftTyAtN (lenEntries gt) (lenEntries pre) t) (shiftKindAtN (lenEntries gt) (lenEntries pre) k)
kernelHasKindWkBlock _ [] pre _ d = case actPreOffNilZero Zero pre of
    Refl -> case ctxAppendNil pre of Refl -> d
kernelHasKindWkBlock sig (x : gt) pre t d =
    let d1 = kernelHasKindWkBlock sig gt pre t d
     in case actPreOffNilSucc (lenEntries gt) pre of
            Refl -> case lenActPre (lenEntries gt) Zero SLNil pre of
                Refl ->
                    kindWk
                        sig
                        (lenEntries pre)
                        (ctxAppend (actPreOff (lenEntries gt) Zero SLNil pre) gt)
                        (shiftTyAtN (lenEntries gt) (lenEntries pre) t)
                        (insertPre @x (actPreOff (lenEntries gt) Zero SLNil pre) gt)
                        d1

-- | Substitute 'WfKind' under an arbitrary prefix along a 'KernelSubOk'.
kernelWfKindSubOk ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (k :: Kind) ->
    KernelSubOk sig gt sl g ->
    WfKind sig (ctxAppend pre g) k ->
    WfKind sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) (actKindAt (lenEntries gt) (lenEntries pre) sl k)
kernelWfKindSubOk sig gt [] SLNil pre k KSONil d = case ctxAppendNil pre of
    Refl -> kernelWfKindWkBlock sig gt pre k d
kernelWfKindSubOk sig gt (en : g) (SLCons k0 e0 rest) pre k (KSOCons kso hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = kernelWfKindSubOk sig gt g rest (snocEntry pre en) k kso d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl ->
                                        wfKindSubst
                                            sig
                                            (lenEntries pre)
                                            (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt))
                                            (ctxAppend (actPreOff (lenEntries gt) Zero (SLCons k0 e0 rest) pre) gt)
                                            (shiftRArgN (lenEntries pre) k0)
                                            (shiftEN (lenEntries pre) e0)
                                            (actKindAt (lenEntries gt) (Succ (lenEntries pre)) rest k)
                                            (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit)
                                            d1

-- | Substitute 'HasKind' under an arbitrary prefix along a 'KernelSubOk'.
kernelHasKindSubOk ::
    forall k.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (pre :: List Entry) (t :: Ty) ->
    KernelSubOk sig gt sl g ->
    HasKind sig (ctxAppend pre g) t k ->
    HasKind sig (ctxAppend (actPreOff (lenEntries gt) Zero sl pre) gt) (actTyAt (lenEntries gt) (lenEntries pre) sl t) (actKindAt (lenEntries gt) (lenEntries pre) sl k)
kernelHasKindSubOk sig gt [] SLNil pre t KSONil d = case ctxAppendNil pre of
    Refl -> kernelHasKindWkBlock sig gt pre t d
kernelHasKindSubOk sig gt (en : g) (SLCons k0 e0 rest) pre t (KSOCons kso hit) d =
    case appendSnoc pre en g of
        Refl ->
            let d1 = kernelHasKindSubOk sig gt g rest (snocEntry pre en) t kso d
             in case lenSnoc pre en of
                    Refl -> case actPreSnoc (lenEntries gt) rest pre en of
                        Refl -> case appendSnoc (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en) gt of
                            Refl -> case lenActPre (lenEntries gt) (Succ Zero) rest pre of
                                Refl -> case actPreStep (lenEntries gt) k0 e0 rest pre of
                                    Refl ->
                                        kindSubst
                                            sig
                                            (lenEntries pre)
                                            (ctxAppend (actPreOff (lenEntries gt) (Succ Zero) rest pre) (actEntryAt (lenEntries gt) Zero rest en : gt))
                                            (ctxAppend (actPreOff (lenEntries gt) Zero (SLCons k0 e0 rest) pre) gt)
                                            (shiftRArgN (lenEntries pre) k0)
                                            (shiftEN (lenEntries pre) e0)
                                            (actTyAt (lenEntries gt) (Succ (lenEntries pre)) rest t)
                                            (buildSubUnderPre sig gt k0 e0 (actEntryAt (lenEntries gt) Zero rest en) (actPreOff (lenEntries gt) (Succ Zero) rest pre) hit)
                                            d1

-- | Empty-prefix specialization of 'kernelWfKindSubOk'.
kernelWfKindSubOk0 ::
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (k :: Kind) ->
    KernelSubOk sig gt sl g ->
    WfKind sig g k ->
    WfKind sig gt (actKindAt (lenEntries gt) Zero sl k)
kernelWfKindSubOk0 sig gt g sl k kso d = kernelWfKindSubOk sig gt g sl [] k kso d

-- | Empty-prefix specialization of 'kernelHasKindSubOk'.
kernelHasKindSubOk0 ::
    forall k.
    foreach (sig :: Sig) (gt :: List Entry) (g :: List Entry) (sl :: SubList) (t :: Ty) ->
    KernelSubOk sig gt sl g ->
    HasKind sig g t k ->
    HasKind sig gt (actTyAt (lenEntries gt) Zero sl t) (actKindAt (lenEntries gt) Zero sl k)
kernelHasKindSubOk0 sig gt g sl t kso d = kernelHasKindSubOk sig gt g sl [] t kso d

-- ---------------------------------------------------------------------------
-- 4. Single-entry bridge with AppendixC.VecSubst
-- ---------------------------------------------------------------------------

-- | Acting with the empty substitution list at target length zero fixes any entry.
actEntryAtZeroNil :: foreach (en :: Entry) -> actEntryAt Zero Zero SLNil en :~: en
actEntryAtZeroNil (EType _) = Refl
actEntryAtZeroNil (ETerm _) = Refl
actEntryAtZeroNil (ERet _) = Refl
actEntryAtZeroNil (ETypeR _) = Refl
actEntryAtZeroNil (ECoer _ _) = Refl
actEntryAtZeroNil (ECoerR _ _) = Refl
actEntryAtZeroNil (ESizeOrd _) = Refl
actEntryAtZeroNil (ESizeSub _ _) = Refl

-- | Convert a single-entry closed 'KernelSubOk' to a 'VecSubstOk'.
kernelSubSingleToVec ::
    foreach (sig :: Sig) (k0 :: RArg) (e0 :: Expr) (en :: Entry) ->
    KernelSubOk sig [] (SLCons k0 e0 SLNil) [en] ->
    VecSubstOk sig [] [MkSubItem k0 e0] [en]
kernelSubSingleToVec _ _ _ en (KSOCons KSONil hit) =
    case actEntryAtZeroNil en of
        Refl -> VSCons (Is en) hit VSNil

-- | Convert a single-entry closed 'VecSubstOk' to a 'KernelSubOk'.
vecSingleToKernelSub ::
    foreach (sig :: Sig) (k0 :: RArg) (e0 :: Expr) (en :: Entry) ->
    VecSubstOk sig [] [MkSubItem k0 e0] [en] ->
    KernelSubOk sig [] (SLCons k0 e0 SLNil) [en]
vecSingleToKernelSub _ _ _ en (VSCons _ hit VSNil) =
    case actEntryAtZeroNil en of
        Refl -> KSOCons KSONil hit

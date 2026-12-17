{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Syntactic determinacy of kinding, typing, nominal coercions, and
representational coercions (Eisenberg's thesis, Appendix C, Lemma C.20,
parts 1 and 2; part 3 is "DHCore.Dep.Step".'DHCore.Dep.Step.stepUnique').

All four judgments are unconditionally deterministic with no 'WfSig' or
'WfCtx' premises: positional 'Nat' indices determine signature and context
entries uniquely, and every rule fixes its output type, kind, or endpoints
from its syntax and sub-derivations.
-}
module DHCore.Dep.AppendixC.Determinacy (
    CoEndsEq (..),
    CoArgsEndsEq (..),
    lookupEntryUnique (..),
    kindUnique (..),
    tyUnique (..),
    coUnique (..),
    coArgsUnique (..),
    kcoUnique (..),
    rcoUnique (..),
    rcoArgsUnique (..),
    subMultUnique (..),
    SameSubMultShape (..),
    SubMultAgreement (..),
    subMultShapeUnique (..),
) where

import DHCore.Dep.Context (lookupEntryUnique)
import DHCore.Dep.Step (Eq2 (..))
import DHCore.Dep.Step qualified as Step
import DHCore.Dep.Syntax (SubMultCo (..), Ty)
import DHCore.Dep.Typing (
    CoArgs,
    CoHas,
    HasKind,
    HasTypeM,
    KCoHas,
    RCoArgs,
    RCoHas,
    RuntimeType (..),
    SubMultHas (..),
 )
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))

-- | Equality of both endpoints of two coercion derivations.
type CoEndsEq :: a -> a -> a -> a -> Type
data CoEndsEq l1 r1 l2 r2 where
    CoEndsEq :: l1 :~: l2 -> r1 :~: r2 -> CoEndsEq l1 r1 l2 r2

-- | Equality of both endpoint lists of two coercion-argument derivations.
type CoArgsEndsEq :: a -> a -> a -> a -> Type
data CoArgsEndsEq l1 r1 l2 r2 where
    CoArgsEndsEq :: l1 :~: l2 -> r1 :~: r2 -> CoArgsEndsEq l1 r1 l2 r2

-- | Lemma C.20 part 1 (kinding): @HasKind sig g t k1@ and @HasKind sig g t k2@ imply @k1 :~: k2@.
kindUnique :: HasKind sig g t k1 -> HasKind sig g t k2 -> k1 :~: k2
kindUnique = Step.kindUnique

-- | Lemma C.20 part 1 (typing): @HasTypeM m sig g e a1@ and @HasTypeM m sig g e a2@ imply @a1 :~: a2@.
tyUnique :: HasTypeM m sig g e a1 -> HasTypeM m sig g e a2 -> a1 :~: a2
tyUnique = Step.tyUnique

-- | Lemma C.20 part 2 (nominal coercions): @CoHas@ determines both endpoints uniquely.
coUnique :: CoHas sig g co l1 r1 -> CoHas sig g co l2 r2 -> CoEndsEq l1 r1 l2 r2
coUnique d1 d2 = case Step.coUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

-- | Determinacy for nominal coercion argument lists.
coArgsUnique :: CoArgs sig g kos l1 r1 -> CoArgs sig g kos l2 r2 -> CoArgsEndsEq l1 r1 l2 r2
coArgsUnique ds1 ds2 = case Step.coArgsUnique ds1 ds2 of
    Eq2 eqL eqR -> CoArgsEndsEq eqL eqR

-- | Determinacy for kind coercions: @KCoHas@ determines both endpoints uniquely.
kcoUnique :: KCoHas sig g kco k1 r1 -> KCoHas sig g kco k2 r2 -> CoEndsEq k1 r1 k2 r2
kcoUnique d1 d2 = case Step.kcoUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

-- | Lemma C.20 part 2 (representational coercions): @RCoHas@ determines both endpoints uniquely.
rcoUnique :: RCoHas sig g rco l1 r1 -> RCoHas sig g rco l2 r2 -> CoEndsEq l1 r1 l2 r2
rcoUnique d1 d2 = case Step.rcoUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

-- | Determinacy for role-tagged representational coercion argument lists.
rcoArgsUnique :: RCoArgs sig g rargs rs1 l1 r1 -> RCoArgs sig g rargs rs2 l2 r2 -> CoArgsEndsEq l1 r1 l2 r2
rcoArgsUnique ds1 ds2 = case Step.rcoArgsUnique ds1 ds2 of
    Eq2 eqL eqR -> CoArgsEndsEq eqL eqR

-- | Determinacy for directional sub-multiplicity coercions.
subMultUnique :: SubMultHas sig g sc l1 r1 -> SubMultHas sig g sc l2 r2 -> CoEndsEq l1 r1 l2 r2
subMultUnique d1 d2 = case Step.subMultUnique d1 d2 of
    Eq2 eqL eqR -> CoEndsEq eqL eqR

{- | Compare the syntax obtained by omitting the two stored arrow
classifiers at each 'SMCoOne' and 'SMCoArr'. The relation descends only
through 'SubMultCo' children. All other fields, including any expressions
inside types, must be identical.
-}
type SameSubMultShape :: SubMultCo -> SubMultCo -> Type
data SameSubMultShape sc sc' where
    SameSMRefl :: SameSubMultShape (SMCoRefl t) (SMCoRefl t)
    SameSMOne :: SameSubMultShape (SMCoOne tm mf w ha hb a b) (SMCoOne tm mf w ha' hb' a b)
    SameSMArr ::
        SameSubMultShape ca ca' ->
        SameSubMultShape cb cb' ->
        SameSubMultShape (SMCoArr tm mf mp ha hb ca cb) (SMCoArr tm mf mp ha' hb' ca' cb')
    SameSMAll :: SameSubMultShape c c' -> SameSubMultShape (SMCoAll tm mf k c) (SMCoAll tm mf k c')
    SameSMPi :: SameSubMultShape c c' -> SameSubMultShape (SMCoPi tm vis mp a c) (SMCoPi tm vis mp a c')
    SameSMTrans ::
        SameSubMultShape ca ca' ->
        SameSubMultShape cb cb' ->
        SameSubMultShape (SMCoTrans ca cb) (SMCoTrans ca' cb')

-- | The annotated coercions and both of their endpoints coincide.
type SubMultAgreement :: SubMultCo -> SubMultCo -> Ty -> Ty -> Ty -> Ty -> Type
data SubMultAgreement sc sc' l r l' r' where
    SubMultAgreement :: SubMultAgreement sc sc l r l r

{- | Typing determines the omitted classifiers in agreeing contexts.
For an arrow, first identify the child endpoints. Then compare the
classifiers of their common domain and codomain by kind determinacy.
-}
subMultShapeUnique ::
    Step.CtxAgree g g' ->
    SameSubMultShape sc sc' ->
    SubMultHas sig g sc l r ->
    SubMultHas sig g' sc' l' r' ->
    SubMultAgreement sc sc' l r l' r'
subMultShapeUnique _ SameSMRefl SMRefl SMRefl = SubMultAgreement
subMultShapeUnique ag SameSMOne (SMOne _ _ (RuntimeType _ ka) (RuntimeType _ kb)) (SMOne _ _ (RuntimeType _ ka') (RuntimeType _ kb')) =
    case Step.kindUniqueAgree ag ka ka' of
        Refl -> case Step.kindUniqueAgree ag kb kb' of
            Refl -> SubMultAgreement
subMultShapeUnique ag (SameSMArr ca cb) (SMArr _ _ (RuntimeType _ ka) _ (RuntimeType _ kb) _ da db) (SMArr _ _ (RuntimeType _ ka') _ (RuntimeType _ kb') _ da' db') =
    case subMultShapeUnique ag ca da da' of
        SubMultAgreement -> case subMultShapeUnique ag cb db db' of
            SubMultAgreement -> case Step.kindUniqueAgree ag ka ka' of
                Refl -> case Step.kindUniqueAgree ag kb kb' of
                    Refl -> SubMultAgreement
subMultShapeUnique ag (SameSMAll c) (SMAll _ _ _ _ d) (SMAll _ _ _ _ d') =
    case subMultShapeUnique (Step.CtxAgreeCons ag) c d d' of
        SubMultAgreement -> SubMultAgreement
subMultShapeUnique ag (SameSMPi c) (SMPi _ _ _ _ _ _ d) (SMPi _ _ _ _ _ _ d') =
    case subMultShapeUnique (Step.CtxAgreeCons ag) c d d' of
        SubMultAgreement -> SubMultAgreement
subMultShapeUnique ag (SameSMTrans ca cb) (SMTrans da db) (SMTrans da' db') =
    case subMultShapeUnique ag ca da da' of
        SubMultAgreement -> case subMultShapeUnique ag cb db db' of
            SubMultAgreement -> SubMultAgreement

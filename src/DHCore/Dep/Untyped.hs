{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | The erased terms of the consistency proof of the second kernel (Note
[Erased terms] in "DHCore.Dep.Erase"): one syntax for types and
expressions, without type annotations, casts and coercions.

The commutation proofs use the single-sorted embedding from "Data.Syntax.DeBruijn.Dependent".
-}
module DHCore.Dep.Untyped (
    VisibilityClass (..),
    U (..),
    intOfU (..),
    IntSource (..),
    intSource,
    litOfU (..),
    LitSource (..),
    litSource,
    uBullet (..),
    shiftU (..),
    shiftUs (..),
    substVarU (..),
    substU (..),
    substUs (..),
    applyU (..),
    applyTyU (..),
    uConApp (..),
    UConSpine (..),
    uConSpineAcc (..),
    uConSpine (..),
    nthU (..),
    shiftApplyU (..),
    substApplyU (..),
    shiftApplyTyU (..),
    substApplyTyU (..),
    shiftNthU (..),
    substNthU (..),
    openU (..),
    shiftOpenU (..),
    substOpenU (..),
    substParamsU (..),
    substParamsUs (..),
    substParamsApplyU (..),
    substParamsApplyTyU (..),
    shiftParamsU (..),
    shiftParamsUs (..),
    substSubstParamsU (..),
    substSubstParamsUs (..),
    substShiftU (..),
    substShiftUs (..),
    shiftShiftU (..),
    shiftShiftUs (..),
    shiftSubstU (..),
    shiftSubstUs (..),
    shiftInstU (..),
    shiftInstUs (..),
    substSubstU (..),
    substSubstUs (..),
) where

import DHCore.Arith (
    Dich (..),
    LE (..),
    Tri (..),
    dich,
    leShiftVar,
    leSuccR,
    leToLtSucc,
    leTrans,
    ltLeTrans,
    ltSuccR,
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVarE,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Dep.Prim (PrimLit (..), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth)
import DHCore.Dep.Prim.Ops (PrimOp1, PrimOp2)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Syntax.DeBruijn.Dependent (
    Arg (..),
    Tm (..),
    Tm1,
    nthTm1 (..),
    shiftTm (..),
    shiftTms (..),
 )
import Data.Type.Equality (sym, (:~:) (Refl))
import GHC.List (List)

-- | Nominal classes of value and private dictionary binders.
data VisibilityClass = VisibleClass | InvisibleClass | DictionaryClass
    deriving (Eq, Show)

-- | Erased terms. See Note [Erased terms] in "DHCore.Dep.Erase".
data U
    = -- | A variable.
      UVar Nat
    | -- | The nominal class of a function binder.
      UVisibility VisibilityClass
    | -- | An unboxed primitive literal.
      ULit PrimLit
    | -- | A lambda: a term, type or coercion lambda. The body binds index 0.
      ULam U
    | -- | A package witness and payload.
      UPack U U
    | -- | A package opening. The payload binds index zero and the witness binds index one.
      UOpen U U
    | -- | An application to a term, a type or a coercion.
      UApp U U
    | {- | A constructor: the datatype, the constructor and the arguments
      (existential types, a constant for each equation, and fields).
      -}
      UCon Nat Nat (List U)
    | {- | A former that is not a redex: a tag, a datatype and the arguments.
      See Note [Erased terms] in "DHCore.Dep.Erase".
      -}
      UNode Nat Nat (List U)
    | -- | A curried type application.
      UTyApp U U
    | -- | A binder that is not a lambda (the body of a type former).
      UBind U
    | -- | A nominal barrier: newtype unfolding and phantom dropping do not cross it.
      UNom U
    | -- | An ordinary match.
      UCase U (List U)
    | -- | Target-width addition with two strict operands.
      UIntAdd IntWidth U U
    | -- | Total unary primitive operation.
      UPrimOp1 IntWidth PrimOp1 U
    | -- | Total binary primitive operation.
      UPrimOp2 IntWidth PrimOp2 U U
    | -- | Unboxed sum value: zero-based alternative tag and payload.
      UUSum Nat U
    | -- | Strict unboxed sum case: scrutinee and alternative functions.
      UCaseUSum U (List U)
    | -- | A strict literal match. Each branch binds the observed literal.
      UCaseLit U (List PrimLit) (List U) U
    | -- | A retained match: an alternative also gets a constant.
      UCaseR U (List U)
    | -- | A saturated family application with nominal arguments.
      UFam Nat (List U)
    | -- | A fixed point. The body binds index 0.
      UFix U
    deriving (Eq, Show)

-- | Read an Int literal without evaluating its term.
intOfU :: U -> Maybe Signed
intOfU (ULit (LInt n)) = Just n
intOfU _ = Nothing

-- | Evidence that the nominal term is or is not an Int literal.
type IntSource :: U -> Type
data IntSource u where
    SourceInt :: IntSource (ULit (LInt n))
    SourceOther :: intOfU u :~: Nothing -> IntSource u

-- | Classify a nominal term for complete development of Int addition.
intSource :: foreach (u :: U) -> IntSource u
intSource (ULit (LInt _)) = SourceInt
intSource (UVar _) = SourceOther Refl
intSource (UVisibility _) = SourceOther Refl
intSource (ULit (LChar _)) = SourceOther Refl
intSource (ULit (LWord _)) = SourceOther Refl
intSource (ULit (LFloat _)) = SourceOther Refl
intSource (ULit (LDouble _)) = SourceOther Refl
intSource (ULit (LBigNat _)) = SourceOther Refl
intSource (ULit LUnit) = SourceOther Refl
intSource (ULit (LAddr _)) = SourceOther Refl
intSource (ULit (LInt8 _)) = SourceOther Refl
intSource (ULit (LInt16 _)) = SourceOther Refl
intSource (ULit (LInt32 _)) = SourceOther Refl
intSource (ULit (LInt64 _)) = SourceOther Refl
intSource (ULit (LWord8 _)) = SourceOther Refl
intSource (ULit (LWord16 _)) = SourceOther Refl
intSource (ULit (LWord32 _)) = SourceOther Refl
intSource (ULit (LWord64 _)) = SourceOther Refl
intSource (ULam _) = SourceOther Refl
intSource (UPack _ _) = SourceOther Refl
intSource (UOpen _ _) = SourceOther Refl
intSource (UApp _ _) = SourceOther Refl
intSource (UCon _ _ _) = SourceOther Refl
intSource (UNode _ _ _) = SourceOther Refl
intSource (UTyApp _ _) = SourceOther Refl
intSource (UBind _) = SourceOther Refl
intSource (UNom _) = SourceOther Refl
intSource (UCase _ _) = SourceOther Refl
intSource (UCaseLit _ _ _ _) = SourceOther Refl
intSource (UCaseR _ _) = SourceOther Refl
intSource (UFam _ _) = SourceOther Refl
intSource (UFix _) = SourceOther Refl
intSource (UIntAdd _ _ _) = SourceOther Refl
intSource (UPrimOp1 _ _ _) = SourceOther Refl
intSource (UPrimOp2 _ _ _ _) = SourceOther Refl
intSource (UUSum _ _) = SourceOther Refl
intSource (UCaseUSum _ _) = SourceOther Refl

-- | Read any primitive literal without evaluating its term.
litOfU :: U -> Maybe PrimLit
litOfU (ULit l) = Just l
litOfU _ = Nothing

-- | Evidence that the nominal term is or is not a primitive literal.
type LitSource :: U -> Type
data LitSource u where
    SourceLit :: LitSource (ULit l)
    SourceNotLit :: litOfU u :~: Nothing -> LitSource u

-- | Classify a nominal term for complete development of primitive operations.
litSource :: foreach (u :: U) -> LitSource u
litSource (ULit _) = SourceLit
litSource (UVar _) = SourceNotLit Refl
litSource (UVisibility _) = SourceNotLit Refl
litSource (ULam _) = SourceNotLit Refl
litSource (UPack _ _) = SourceNotLit Refl
litSource (UOpen _ _) = SourceNotLit Refl
litSource (UApp _ _) = SourceNotLit Refl
litSource (UCon _ _ _) = SourceNotLit Refl
litSource (UNode _ _ _) = SourceNotLit Refl
litSource (UTyApp _ _) = SourceNotLit Refl
litSource (UBind _) = SourceNotLit Refl
litSource (UNom _) = SourceNotLit Refl
litSource (UCase _ _) = SourceNotLit Refl
litSource (UCaseLit _ _ _ _) = SourceNotLit Refl
litSource (UCaseR _ _) = SourceNotLit Refl
litSource (UFam _ _) = SourceNotLit Refl
litSource (UFix _) = SourceNotLit Refl
litSource (UIntAdd _ _ _) = SourceNotLit Refl
litSource (UPrimOp1 _ _ _) = SourceNotLit Refl
litSource (UPrimOp2 _ _ _ _) = SourceNotLit Refl
litSource (UUSum _ _) = SourceNotLit Refl
litSource (UCaseUSum _ _) = SourceNotLit Refl

-- | Make a gap for a new variable at position @c@.
shiftU :: Nat -> U -> U
shiftU c (UVar x) = UVar (shiftVar c x)
shiftU _ (UVisibility a0) = UVisibility a0
shiftU _ (ULit a0) = ULit a0
shiftU c (ULam a0) = ULam (shiftU (Succ c) a0)
shiftU c (UPack a0 a1) = UPack (shiftU c a0) (shiftU c a1)
shiftU c (UOpen a0 a1) = UOpen (shiftU c a0) (shiftU (Succ (Succ c)) a1)
shiftU c (UIntAdd w a0 a1) = UIntAdd w (shiftU c a0) (shiftU c a1)
shiftU c (UPrimOp1 w op a0) = UPrimOp1 w op (shiftU c a0)
shiftU c (UPrimOp2 w op a0 a1) = UPrimOp2 w op (shiftU c a0) (shiftU c a1)
shiftU c (UUSum tag a0) = UUSum tag (shiftU c a0)
shiftU c (UCaseUSum a0 a1) = UCaseUSum (shiftU c a0) (shiftUs c a1)
shiftU c (UApp a0 a1) = UApp (shiftU c a0) (shiftU c a1)
shiftU c (UCon a0 a1 a2) = UCon a0 a1 (shiftUs c a2)
shiftU c (UNode a0 a1 a2) = UNode a0 a1 (shiftUs c a2)
shiftU c (UTyApp a0 a1) = UTyApp (shiftU c a0) (shiftU c a1)
shiftU c (UBind a0) = UBind (shiftU (Succ c) a0)
shiftU c (UNom a0) = UNom (shiftU c a0)
shiftU c (UCase a0 a1) = UCase (shiftU c a0) (shiftUs c a1)
shiftU c (UCaseLit a0 a1 a2 a3) = UCaseLit (shiftU c a0) a1 (shiftUs (Succ c) a2) (shiftU (Succ c) a3)
shiftU c (UCaseR a0 a1) = UCaseR (shiftU c a0) (shiftUs c a1)
shiftU c (UFam a0 a1) = UFam a0 (shiftUs c a1)
shiftU c (UFix a0) = UFix (shiftU (Succ c) a0)

-- | 'shiftU' on each term of a list.
shiftUs :: Nat -> List U -> List U
shiftUs _ [] = []
shiftUs c (t : ts) = shiftU c t : shiftUs c ts

-- | The result of a substitution at one variable occurrence.
substVarU :: U -> Maybe Nat -> U
substVarU s Nothing = s
substVarU _ (Just y) = UVar y

{- | Substitute @s@ for the variable at position @c@, and remove @c@ from the
scope.
-}
substU :: Nat -> U -> U -> U
substU c s (UVar x) = substVarU s (thick c x)
substU _ _ (UVisibility a0) = UVisibility a0
substU _ _ (ULit a0) = ULit a0
substU c s (ULam a0) = ULam (substU (Succ c) (shiftU Zero s) a0)
substU c s (UPack a0 a1) = UPack (substU c s a0) (substU c s a1)
substU c s (UOpen a0 a1) = UOpen (substU c s a0) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) a1)
substU c s (UIntAdd w a0 a1) = UIntAdd w (substU c s a0) (substU c s a1)
substU c s (UPrimOp1 w op a0) = UPrimOp1 w op (substU c s a0)
substU c s (UPrimOp2 w op a0 a1) = UPrimOp2 w op (substU c s a0) (substU c s a1)
substU c s (UUSum tag a0) = UUSum tag (substU c s a0)
substU c s (UCaseUSum a0 a1) = UCaseUSum (substU c s a0) (substUs c s a1)
substU c s (UApp a0 a1) = UApp (substU c s a0) (substU c s a1)
substU c s (UCon a0 a1 a2) = UCon a0 a1 (substUs c s a2)
substU c s (UNode a0 a1 a2) = UNode a0 a1 (substUs c s a2)
substU c s (UTyApp a0 a1) = UTyApp (substU c s a0) (substU c s a1)
substU c s (UBind a0) = UBind (substU (Succ c) (shiftU Zero s) a0)
substU c s (UNom a0) = UNom (substU c s a0)
substU c s (UCase a0 a1) = UCase (substU c s a0) (substUs c s a1)
substU c s (UCaseLit a0 a1 a2 a3) = UCaseLit (substU c s a0) a1 (substUs (Succ c) (shiftU Zero s) a2) (substU (Succ c) (shiftU Zero s) a3)
substU c s (UCaseR a0 a1) = UCaseR (substU c s a0) (substUs c s a1)
substU c s (UFam a0 a1) = UFam a0 (substUs c s a1)
substU c s (UFix a0) = UFix (substU (Succ c) (shiftU Zero s) a0)

-- | 'substU' on each term of a list.
substUs :: Nat -> U -> List U -> List U
substUs _ _ [] = []
substUs c s (t : ts) = substU c s t : substUs c s ts

-- | Closed dummy erased term (the erasure of 'unitBody', disjoint from @UNode Zero@).
uBullet :: U
uBullet = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []

-- | An application to many arguments.
applyU :: U -> List U -> U
applyU f [] = f
applyU f (a : as) = applyU (UApp f a) as

-- | Curried type application to a list of argument terms, left to right.
applyTyU :: U -> List U -> U
applyTyU f [] = f
applyTyU f (a : as) = applyTyU (UTyApp f a) as

-- | An erased type constructor applied to a list of argument terms.
uConApp :: Nat -> List U -> U
uConApp d as = applyTyU (UNode Zero d []) as

-- | The result of decomposing an erased curried type-constructor spine.
data UConSpine
    = NoUConSpine
    | IsUConSpine Nat (List U)
    deriving (Eq, Show)

-- | Accumulate arguments of a curried type-constructor spine.
uConSpineAcc :: U -> List U -> UConSpine
uConSpineAcc (UNode Zero d []) acc = IsUConSpine d acc
uConSpineAcc (UTyApp f a) acc = uConSpineAcc f (a : acc)
uConSpineAcc (UNode Zero _ (_ : _)) _ = NoUConSpine
uConSpineAcc (UNode (Succ _) _ _) _ = NoUConSpine
uConSpineAcc (UVisibility _) _ = NoUConSpine
uConSpineAcc (ULit _) _ = NoUConSpine
uConSpineAcc (UVar _) _ = NoUConSpine
uConSpineAcc (ULam _) _ = NoUConSpine
uConSpineAcc (UIntAdd _ _ _) _ = NoUConSpine
uConSpineAcc (UPrimOp1 _ _ _) _ = NoUConSpine
uConSpineAcc (UPrimOp2 _ _ _ _) _ = NoUConSpine
uConSpineAcc (UUSum _ _) _ = NoUConSpine
uConSpineAcc (UCaseUSum _ _) _ = NoUConSpine
uConSpineAcc (UApp _ _) _ = NoUConSpine
uConSpineAcc (UPack _ _) _ = NoUConSpine
uConSpineAcc (UOpen _ _) _ = NoUConSpine
uConSpineAcc (UCon _ _ _) _ = NoUConSpine
uConSpineAcc (UBind _) _ = NoUConSpine
uConSpineAcc (UNom _) _ = NoUConSpine
uConSpineAcc (UCase _ _) _ = NoUConSpine
uConSpineAcc (UCaseLit _ _ _ _) _ = NoUConSpine
uConSpineAcc (UCaseR _ _) _ = NoUConSpine
uConSpineAcc (UFam _ _) _ = NoUConSpine
uConSpineAcc (UFix _) _ = NoUConSpine

-- | Decompose an erased type-constructor spine @uConApp d as@.
uConSpine :: U -> UConSpine
uConSpine u = uConSpineAcc u []

-- | The term at a position of a list, or 'uBullet' when the list is too short.
nthU :: List U -> Nat -> U
nthU [] _ = UNode (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) Zero []
nthU (a : _) Zero = a
nthU (_ : as) (Succ i) = nthU as i

-- | A shift moves into an application to many arguments.
shiftApplyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyU f as) :~: applyU (shiftU c f) (shiftUs c as)
shiftApplyU _ _ [] = Refl
shiftApplyU c f (a : as) = case shiftApplyU c (UApp f a) as of Refl -> Refl

-- | A substitution moves into an application to many arguments.
substApplyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyU f as) :~: applyU (substU c s f) (substUs c s as)
substApplyU _ _ _ [] = Refl
substApplyU c s f (a : as) = case substApplyU c s (UApp f a) as of Refl -> Refl

-- | A shift moves into a curried type application spine.
shiftApplyTyU :: foreach (c :: Nat) (f :: U) (as :: List U) -> shiftU c (applyTyU f as) :~: applyTyU (shiftU c f) (shiftUs c as)
shiftApplyTyU _ _ [] = Refl
shiftApplyTyU c f (a : as) = case shiftApplyTyU c (UTyApp f a) as of Refl -> Refl

-- | A substitution moves into a curried type application spine.
substApplyTyU :: foreach (c :: Nat) (s :: U) (f :: U) (as :: List U) -> substU c s (applyTyU f as) :~: applyTyU (substU c s f) (substUs c s as)
substApplyTyU _ _ _ [] = Refl
substApplyTyU c s f (a : as) = case substApplyTyU c s (UTyApp f a) as of Refl -> Refl

-- | A shift moves into a position of a list.
shiftNthU :: foreach (c :: Nat) (as :: List U) (i :: Nat) -> shiftU c (nthU as i) :~: nthU (shiftUs c as) i
shiftNthU _ [] _ = Refl
shiftNthU _ (_ : _) Zero = Refl
shiftNthU c (_ : as) (Succ i) = shiftNthU c as i

-- | A substitution moves into a position of a list.
substNthU :: foreach (c :: Nat) (s :: U) (as :: List U) (i :: Nat) -> substU c s (nthU as i) :~: nthU (substUs c s as) i
substNthU _ _ [] _ = Refl
substNthU _ _ (_ : _) Zero = Refl
substNthU c s (_ : as) (Succ i) = substNthU c s as i

-- | Instantiate a package body first at its witness, then at its payload.
openU :: U -> U -> U -> U
openU w x b = substU Zero x (substU (Succ Zero) (shiftU Zero w) b)

-- | Opening commutes with weakening.
shiftOpenU :: foreach (c :: Nat) (w :: U) (x :: U) (b :: U) -> shiftU c (openU w x b) :~: openU (shiftU c w) (shiftU c x) (shiftU (Succ (Succ c)) b)
shiftOpenU c w x b = case shiftInstU Zero c LEZero x (substU (Succ Zero) (shiftU Zero w) b) of
    Refl -> case shiftInstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero w) b of
        Refl -> case shiftShiftU (LEZero :: LE Zero c) w of Refl -> Refl

-- | Opening commutes with substitution.
substOpenU :: foreach (c :: Nat) (s :: U) (w :: U) (x :: U) (b :: U) -> substU c s (openU w x b) :~: openU (substU c s w) (substU c s x) (substU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b)
substOpenU c s w x b = case substSubstU Zero c LEZero s x (substU (Succ Zero) (shiftU Zero w) b) of
    Refl -> case substSubstU (Succ Zero) (Succ c) (LESucc LEZero) (shiftU Zero s) (shiftU Zero w) b of
        Refl -> case shiftSubstU Zero c LEZero s w of
            Refl -> case shiftShiftU (LEZero :: LE Zero Zero) s of Refl -> Refl

-- | Simultaneous parameter substitution on erased terms, for newtype unfolding.
substParamsU :: List U -> U -> U
substParamsU _ (UVisibility l) = UVisibility l
substParamsU _ (ULit l) = ULit l
substParamsU us (UVar x) = nthU us x
substParamsU us (ULam b) = ULam (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UPack w x) = UPack (substParamsU us w) (substParamsU us x)
substParamsU us (UOpen p b) = UOpen (substParamsU us p) (substParamsU (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b)
substParamsU us (UIntAdd w f a) = UIntAdd w (substParamsU us f) (substParamsU us a)
substParamsU us (UPrimOp1 w op a) = UPrimOp1 w op (substParamsU us a)
substParamsU us (UPrimOp2 w op f a) = UPrimOp2 w op (substParamsU us f) (substParamsU us a)
substParamsU us (UUSum tag a) = UUSum tag (substParamsU us a)
substParamsU us (UCaseUSum s alts) = UCaseUSum (substParamsU us s) (substParamsUs us alts)
substParamsU us (UApp f a) = UApp (substParamsU us f) (substParamsU us a)
substParamsU us (UCon d i as) = UCon d i (substParamsUs us as)
substParamsU us (UNode t d as) = UNode t d (substParamsUs us as)
substParamsU us (UTyApp f a) = UTyApp (substParamsU us f) (substParamsU us a)
substParamsU us (UBind b) = UBind (substParamsU (UVar Zero : shiftUs Zero us) b)
substParamsU us (UNom a) = UNom (substParamsU us a)
substParamsU us (UCase s alts) = UCase (substParamsU us s) (substParamsUs us alts)
substParamsU us (UCaseLit s keys alts def) = UCaseLit (substParamsU us s) keys (substParamsUs (UVar Zero : shiftUs Zero us) alts) (substParamsU (UVar Zero : shiftUs Zero us) def)
substParamsU us (UCaseR s alts) = UCaseR (substParamsU us s) (substParamsUs us alts)
substParamsU us (UFam f args) = UFam f (substParamsUs us args)
substParamsU us (UFix b) = UFix (substParamsU (UVar Zero : shiftUs Zero us) b)

-- | 'substParamsU' on each term of a list.
substParamsUs :: List U -> List U -> List U
substParamsUs _ [] = []
substParamsUs us (a : as) = substParamsU us a : substParamsUs us as

-- | Parameter substitution moves into an application to many arguments.
substParamsApplyU :: foreach (us :: List U) (f :: U) (as :: List U) -> substParamsU us (applyU f as) :~: applyU (substParamsU us f) (substParamsUs us as)
substParamsApplyU _ _ [] = Refl
substParamsApplyU us f (a : as) = substParamsApplyU us (UApp f a) as

-- | Parameter substitution moves into a curried type application spine.
substParamsApplyTyU :: foreach (us :: List U) (f :: U) (as :: List U) -> substParamsU us (applyTyU f as) :~: applyTyU (substParamsU us f) (substParamsUs us as)
substParamsApplyTyU _ _ [] = Refl
substParamsApplyTyU us f (a : as) = substParamsApplyTyU us (UTyApp f a) as

-- ---------------------------------------------------------------------------
-- Generic Desc1 view and structural law transport
-- ---------------------------------------------------------------------------

-- | Constructor tags with static payloads for 'U'.
data UTag
    = TUVisibility VisibilityClass
    | TULit PrimLit
    | TULam
    | TUPack
    | TUOpen
    | TUApp
    | TUCon Nat Nat
    | TUNode Nat Nat
    | TUTyApp
    | TUBind
    | TUNom
    | TUCase
    | TUIntAdd IntWidth
    | TUPrimOp1 IntWidth PrimOp1
    | TUPrimOp2 IntWidth PrimOp2
    | TUUSum Nat
    | TUCaseUSum
    | TUCaseLit (List PrimLit)
    | TUCaseR
    | TUFam Nat
    | TUFix

-- | Embed 'U' into the generic single-sorted representation 'Tm1'.
toDescU :: U -> Tm1 UTag
toDescU (UVar x) = DVar FZ x
toDescU (UVisibility v) = DCon (TUVisibility v) []
toDescU (ULit l) = DCon (TULit l) []
toDescU (ULam b) = DCon TULam [AUnder (AOne (toDescU b))]
toDescU (UPack w x) = DCon TUPack [AOne (toDescU w), AOne (toDescU x)]
toDescU (UOpen p b) = DCon TUOpen [AOne (toDescU p), AUnder (AUnder (AOne (toDescU b)))]
toDescU (UIntAdd w f a) = DCon (TUIntAdd w) [AOne (toDescU f), AOne (toDescU a)]
toDescU (UPrimOp1 w op a) = DCon (TUPrimOp1 w op) [AOne (toDescU a)]
toDescU (UPrimOp2 w op f a) = DCon (TUPrimOp2 w op) [AOne (toDescU f), AOne (toDescU a)]
toDescU (UUSum tag a) = DCon (TUUSum tag) [AOne (toDescU a)]
toDescU (UCaseUSum s alts) = DCon TUCaseUSum [AOne (toDescU s), AMany (toDescUs alts)]
toDescU (UApp f a) = DCon TUApp [AOne (toDescU f), AOne (toDescU a)]
toDescU (UCon d i as) = DCon (TUCon d i) [AMany (toDescUs as)]
toDescU (UNode t d as) = DCon (TUNode t d) [AMany (toDescUs as)]
toDescU (UTyApp f a) = DCon TUTyApp [AOne (toDescU f), AOne (toDescU a)]
toDescU (UBind b) = DCon TUBind [AUnder (AOne (toDescU b))]
toDescU (UNom a) = DCon TUNom [AOne (toDescU a)]
toDescU (UCase s alts) = DCon TUCase [AOne (toDescU s), AMany (toDescUs alts)]
toDescU (UCaseLit s keys alts def) = DCon (TUCaseLit keys) [AOne (toDescU s), AUnder (AMany (toDescUs alts)), AUnder (AOne (toDescU def))]
toDescU (UCaseR s alts) = DCon TUCaseR [AOne (toDescU s), AMany (toDescUs alts)]
toDescU (UFam f args) = DCon (TUFam f) [AMany (toDescUs args)]
toDescU (UFix b) = DCon TUFix [AUnder (AOne (toDescU b))]

toDescUs :: List U -> List (Tm1 UTag)
toDescUs [] = []
toDescUs (t : ts) = toDescU t : toDescUs ts

-- | Left inverse of 'toDescU' (returns @UVar Zero@ on ill-shaped 'Tm1' values).
fromDescU :: Tm1 UTag -> U
fromDescU (DVar FZ x) = UVar x
fromDescU (DCon (TUVisibility v) []) = UVisibility v
fromDescU (DCon (TULit l) []) = ULit l
fromDescU (DCon TULam [AUnder (AOne b)]) = ULam (fromDescU b)
fromDescU (DCon TUPack [AOne w, AOne x]) = UPack (fromDescU w) (fromDescU x)
fromDescU (DCon TUOpen [AOne p, AUnder (AUnder (AOne b))]) = UOpen (fromDescU p) (fromDescU b)
fromDescU (DCon (TUIntAdd w) [AOne f, AOne a]) = UIntAdd w (fromDescU f) (fromDescU a)
fromDescU (DCon (TUPrimOp1 w op) [AOne a]) = UPrimOp1 w op (fromDescU a)
fromDescU (DCon (TUPrimOp2 w op) [AOne f, AOne a]) = UPrimOp2 w op (fromDescU f) (fromDescU a)
fromDescU (DCon (TUUSum tag) [AOne a]) = UUSum tag (fromDescU a)
fromDescU (DCon TUCaseUSum [AOne s, AMany alts]) = UCaseUSum (fromDescU s) (fromDescUs alts)
fromDescU (DCon TUApp [AOne f, AOne a]) = UApp (fromDescU f) (fromDescU a)
fromDescU (DCon (TUCon d i) [AMany as]) = UCon d i (fromDescUs as)
fromDescU (DCon (TUNode t d) [AMany as]) = UNode t d (fromDescUs as)
fromDescU (DCon TUTyApp [AOne f, AOne a]) = UTyApp (fromDescU f) (fromDescU a)
fromDescU (DCon TUBind [AUnder (AOne b)]) = UBind (fromDescU b)
fromDescU (DCon TUNom [AOne a]) = UNom (fromDescU a)
fromDescU (DCon TUCase [AOne s, AMany alts]) = UCase (fromDescU s) (fromDescUs alts)
fromDescU (DCon (TUCaseLit keys) [AOne s, AUnder (AMany alts), AUnder (AOne def)]) =
    UCaseLit (fromDescU s) keys (fromDescUs alts) (fromDescU def)
fromDescU (DCon TUCaseR [AOne s, AMany alts]) = UCaseR (fromDescU s) (fromDescUs alts)
fromDescU (DCon (TUFam f) [AMany args]) = UFam f (fromDescUs args)
fromDescU (DCon TUFix [AUnder (AOne b)]) = UFix (fromDescU b)
fromDescU _ = UVar Zero

fromDescUs :: List (Tm1 UTag) -> List U
fromDescUs [] = []
fromDescUs (t : ts) = fromDescU t : fromDescUs ts

fromToU :: foreach (t :: U) -> fromDescU (toDescU t) :~: t
fromToU (UVar _) = Refl
fromToU (UVisibility _) = Refl
fromToU (ULit _) = Refl
fromToU (ULam b) = case fromToU b of Refl -> Refl
fromToU (UPack w x) = case fromToU w of Refl -> case fromToU x of Refl -> Refl
fromToU (UOpen p b) = case fromToU p of Refl -> case fromToU b of Refl -> Refl
fromToU (UIntAdd _ f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UPrimOp1 _ _ a) = case fromToU a of Refl -> Refl
fromToU (UPrimOp2 _ _ f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UUSum _ a) = case fromToU a of Refl -> Refl
fromToU (UCaseUSum s alts) = case fromToU s of Refl -> case fromToUs alts of Refl -> Refl
fromToU (UApp f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UCon _ _ as) = case fromToUs as of Refl -> Refl
fromToU (UNode _ _ as) = case fromToUs as of Refl -> Refl
fromToU (UTyApp f a) = case fromToU f of Refl -> case fromToU a of Refl -> Refl
fromToU (UBind b) = case fromToU b of Refl -> Refl
fromToU (UNom a) = case fromToU a of Refl -> Refl
fromToU (UCase s alts) = case fromToU s of Refl -> case fromToUs alts of Refl -> Refl
fromToU (UCaseLit s _ alts def) = case fromToU s of
    Refl -> case fromToUs alts of Refl -> case fromToU def of Refl -> Refl
fromToU (UCaseR s alts) = case fromToU s of Refl -> case fromToUs alts of Refl -> Refl
fromToU (UFam _ args) = case fromToUs args of Refl -> Refl
fromToU (UFix b) = case fromToU b of Refl -> Refl

fromToUs :: foreach (ts :: List U) -> fromDescUs (toDescUs ts) :~: ts
fromToUs [] = Refl
fromToUs (t : ts) = case fromToU t of Refl -> case fromToUs ts of Refl -> Refl

toDescUInj :: foreach (a :: U) (b :: U) -> toDescU a :~: toDescU b -> a :~: b
toDescUInj a b eq = case fromToU a of
    Refl -> case fromToU b of
        Refl -> case eq of Refl -> Refl

toShiftU :: foreach (c :: Nat) (t :: U) -> toDescU (shiftU c t) :~: shiftTm c (toDescU t)
toShiftU _ (UVar _) = Refl
toShiftU _ (UVisibility _) = Refl
toShiftU _ (ULit _) = Refl
toShiftU c (ULam b) = case toShiftU (Succ c) b of Refl -> Refl
toShiftU c (UPack w x) = case toShiftU c w of Refl -> case toShiftU c x of Refl -> Refl
toShiftU c (UOpen p b) = case toShiftU c p of Refl -> case toShiftU (Succ (Succ c)) b of Refl -> Refl
toShiftU c (UIntAdd _ f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UPrimOp1 _ _ a) = case toShiftU c a of Refl -> Refl
toShiftU c (UPrimOp2 _ _ f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UUSum _ a) = case toShiftU c a of Refl -> Refl
toShiftU c (UCaseUSum s alts) = case toShiftU c s of Refl -> case toShiftUs c alts of Refl -> Refl
toShiftU c (UApp f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UCon _ _ as) = case toShiftUs c as of Refl -> Refl
toShiftU c (UNode _ _ as) = case toShiftUs c as of Refl -> Refl
toShiftU c (UTyApp f a) = case toShiftU c f of Refl -> case toShiftU c a of Refl -> Refl
toShiftU c (UBind b) = case toShiftU (Succ c) b of Refl -> Refl
toShiftU c (UNom a) = case toShiftU c a of Refl -> Refl
toShiftU c (UCase s alts) = case toShiftU c s of Refl -> case toShiftUs c alts of Refl -> Refl
toShiftU c (UCaseLit s _ alts def) = case toShiftU c s of
    Refl -> case toShiftUs (Succ c) alts of Refl -> case toShiftU (Succ c) def of Refl -> Refl
toShiftU c (UCaseR s alts) = case toShiftU c s of Refl -> case toShiftUs c alts of Refl -> Refl
toShiftU c (UFam _ args) = case toShiftUs c args of Refl -> Refl
toShiftU c (UFix b) = case toShiftU (Succ c) b of Refl -> Refl

toShiftUs :: foreach (c :: Nat) (ts :: List U) -> toDescUs (shiftUs c ts) :~: shiftTms c (toDescUs ts)
toShiftUs _ [] = Refl
toShiftUs c (t : ts) = case toShiftU c t of Refl -> case toShiftUs c ts of Refl -> Refl

type UBullet1 =
    'DCon
        ('TUNode ('Succ ('Succ ('Succ ('Succ ('Succ ('Succ ('Succ ('Succ ('Succ ('Succ 'Zero)))))))))) 'Zero)
        ['AMany []]

toNthU :: foreach (us :: List U) (i :: Nat) -> toDescU (nthU us i) :~: nthTm1 UBullet1 (toDescUs us) i
toNthU [] _ = Refl
toNthU (_ : _) Zero = Refl
toNthU (_ : us) (Succ i) = toNthU us i

-- | Shift the selected term in the embedding, including the default for an empty list.
shiftNthDesc :: foreach (c :: Nat) (us :: List U) (x :: Nat) -> toDescU (shiftU c (nthU us x)) :~: nthTm1 UBullet1 (toDescUs (shiftUs c us)) x
shiftNthDesc _ [] _ = Refl
shiftNthDesc _ (_ : _) Zero = Refl
shiftNthDesc c (_ : us) (Succ x) = shiftNthDesc c us x

{- Note [Commutation in the erased syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Keep the endpoint order of 'toDescUInj'. The public laws also check the
shift of each replacement, even for an unused parameter. Under a binder,
the substitution laws need the equality for the lifted replacement itself.
They use 'commuteShiftU' directly to avoid traversing both endpoints again.
-}

-- | Structural induction for 'shiftParamsU'. See Note [Commutation in the erased syntax].
shiftParamsDesc :: foreach (c :: Nat) (us :: List U) (u :: U) -> toDescU (shiftU c (substParamsU us u)) :~: toDescU (substParamsU (shiftUs c us) u)
shiftParamsDesc _ _ (UVisibility _) = Refl
shiftParamsDesc _ _ (ULit _) = Refl
shiftParamsDesc c us (UVar x) = case toNthU (shiftUs c us) x of Refl -> shiftNthDesc c us x
shiftParamsDesc c us (ULam b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsDesc (Succ c) (UVar Zero : shiftUs Zero us) b of Refl -> Refl
shiftParamsDesc c us (UPack w x) = case shiftParamsDesc c us w of Refl -> case shiftParamsDesc c us x of Refl -> Refl
shiftParamsDesc c us (UOpen p b) = case shiftParamsDesc c us p of
    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of
        Refl -> case shiftShiftUs (LEZero :: LE Zero (Succ c)) (UVar Zero : shiftUs Zero us) of
            Refl -> case shiftParamsDesc (Succ (Succ c)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
shiftParamsDesc c us (UIntAdd _ f a) = case shiftParamsDesc c us f of Refl -> case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UPrimOp2 _ _ f a) = case shiftParamsDesc c us f of Refl -> case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UApp f a) = case shiftParamsDesc c us f of Refl -> case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UCon _ _ as) = case shiftParamsDescs c us as of Refl -> Refl
shiftParamsDesc c us (UNode _ _ as) = case shiftParamsDescs c us as of Refl -> Refl
shiftParamsDesc c us (UTyApp f a) = case shiftParamsDesc c us f of Refl -> case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UBind b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsDesc (Succ c) (UVar Zero : shiftUs Zero us) b of Refl -> Refl
shiftParamsDesc c us (UPrimOp1 _ _ a) = case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UUSum _ a) = case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UNom a) = case shiftParamsDesc c us a of Refl -> Refl
shiftParamsDesc c us (UCaseUSum s alts) = case shiftParamsDesc c us s of Refl -> case shiftParamsDescs c us alts of Refl -> Refl
shiftParamsDesc c us (UCase s alts) = case shiftParamsDesc c us s of Refl -> case shiftParamsDescs c us alts of Refl -> Refl
shiftParamsDesc c us (UCaseLit s _ alts def) = case shiftParamsDesc c us s of
    Refl -> case shiftShiftUs (LEZero :: LE Zero c) us of
        Refl -> case shiftParamsDescs (Succ c) (UVar Zero : shiftUs Zero us) alts of
            Refl -> case shiftParamsDesc (Succ c) (UVar Zero : shiftUs Zero us) def of Refl -> Refl
shiftParamsDesc c us (UCaseR s alts) = case shiftParamsDesc c us s of Refl -> case shiftParamsDescs c us alts of Refl -> Refl
shiftParamsDesc c us (UFam _ args) = case shiftParamsDescs c us args of Refl -> Refl
shiftParamsDesc c us (UFix b) = case shiftShiftUs (LEZero :: LE Zero c) us of
    Refl -> case shiftParamsDesc (Succ c) (UVar Zero : shiftUs Zero us) b of Refl -> Refl

-- | 'shiftParamsDesc' on each term of a list.
shiftParamsDescs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> toDescUs (shiftUs c (substParamsUs us as)) :~: toDescUs (substParamsUs (shiftUs c us) as)
shiftParamsDescs _ _ [] = Refl
shiftParamsDescs c us (a : as) = case shiftParamsDesc c us a of Refl -> case shiftParamsDescs c us as of Refl -> Refl

-- | A shift moves into parameter substitution on erased terms.
shiftParamsU :: foreach (c :: Nat) (us :: List U) (u :: U) -> shiftU c (substParamsU us u) :~: substParamsU (shiftUs c us) u
shiftParamsU c us u =
    toDescUInj (shiftU c (substParamsU us u)) (substParamsU (shiftUs c us) u) $
        case shiftParamsDesc c us u of
            Refl -> case toShiftUs c us of Refl -> Refl

-- | 'shiftParamsU' on each term of a list.
shiftParamsUs :: foreach (c :: Nat) (us :: List U) (as :: List U) -> shiftUs c (substParamsUs us as) :~: substParamsUs (shiftUs c us) as
shiftParamsUs _ _ [] = Refl
shiftParamsUs c us (a : as) = case shiftParamsU c us a of
    Refl -> case shiftParamsUs c us as of Refl -> Refl

-- | Structural induction for 'substSubstParamsU'. See Note [Commutation in the erased syntax].
substParamsDesc :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> toDescU (substU c s (substParamsU us u)) :~: toDescU (substParamsU (substUs c s us) u)
substParamsDesc _ _ _ (UVisibility _) = Refl
substParamsDesc _ _ _ (ULit _) = Refl
substParamsDesc c s us (UVar x) = case substNthU c s us x of Refl -> Refl
substParamsDesc c s us (ULam b) = case toShiftU Zero s of
    Refl -> case commuteShiftUs Zero c LEZero s us of
        Refl -> case substParamsDesc (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of Refl -> Refl
substParamsDesc c s us (UPack w x) = case substParamsDesc c s us w of Refl -> case substParamsDesc c s us x of Refl -> Refl
substParamsDesc c s us (UOpen p b) = case substParamsDesc c s us p of
    Refl -> case toShiftU Zero s of
        Refl -> case commuteShiftUs Zero c LEZero s us of
            Refl -> case commuteShiftUs Zero (Succ c) LEZero (shiftU Zero s) (UVar Zero : shiftUs Zero us) of
                Refl -> case substParamsDesc (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) (UVar Zero : shiftUs Zero (UVar Zero : shiftUs Zero us)) b of Refl -> Refl
substParamsDesc c s us (UIntAdd _ f a) = case substParamsDesc c s us f of Refl -> case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UPrimOp2 _ _ f a) = case substParamsDesc c s us f of Refl -> case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UApp f a) = case substParamsDesc c s us f of Refl -> case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UCon _ _ as) = case substParamsDescs c s us as of Refl -> Refl
substParamsDesc c s us (UNode _ _ as) = case substParamsDescs c s us as of Refl -> Refl
substParamsDesc c s us (UTyApp f a) = case substParamsDesc c s us f of Refl -> case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UBind b) = case toShiftU Zero s of
    Refl -> case commuteShiftUs Zero c LEZero s us of
        Refl -> case substParamsDesc (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of Refl -> Refl
substParamsDesc c s us (UPrimOp1 _ _ a) = case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UUSum _ a) = case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UNom a) = case substParamsDesc c s us a of Refl -> Refl
substParamsDesc c s us (UCaseUSum s0 alts) = case substParamsDesc c s us s0 of Refl -> case substParamsDescs c s us alts of Refl -> Refl
substParamsDesc c s us (UCase s0 alts) = case substParamsDesc c s us s0 of Refl -> case substParamsDescs c s us alts of Refl -> Refl
substParamsDesc c s us (UCaseLit s0 _ alts def) = case substParamsDesc c s us s0 of
    Refl -> case toShiftU Zero s of
        Refl -> case commuteShiftUs Zero c LEZero s us of
            Refl -> case substParamsDescs (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) alts of
                Refl -> case substParamsDesc (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) def of Refl -> Refl
substParamsDesc c s us (UCaseR s0 alts) = case substParamsDesc c s us s0 of Refl -> case substParamsDescs c s us alts of Refl -> Refl
substParamsDesc c s us (UFam _ args) = case substParamsDescs c s us args of Refl -> Refl
substParamsDesc c s us (UFix b) = case toShiftU Zero s of
    Refl -> case commuteShiftUs Zero c LEZero s us of
        Refl -> case substParamsDesc (Succ c) (shiftU Zero s) (UVar Zero : shiftUs Zero us) b of Refl -> Refl

-- | 'substParamsDesc' on each term of a list.
substParamsDescs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> toDescUs (substUs c s (substParamsUs us as)) :~: toDescUs (substParamsUs (substUs c s us) as)
substParamsDescs _ _ _ [] = Refl
substParamsDescs c s us (a : as) = case substParamsDesc c s us a of Refl -> case substParamsDescs c s us as of Refl -> Refl

-- | A substitution moves into parameter substitution on erased terms.
substSubstParamsU :: foreach (c :: Nat) (s :: U) (us :: List U) (u :: U) -> substU c s (substParamsU us u) :~: substParamsU (substUs c s us) u
substSubstParamsU c s us u =
    toDescUInj (substU c s (substParamsU us u)) (substParamsU (substUs c s us) u) $
        case substParamsDesc c s us u of
            Refl -> case commuteShiftUs Zero c LEZero s us of Refl -> Refl

-- | 'substSubstParamsU' on each term of a list.
substSubstParamsUs :: foreach (c :: Nat) (s :: U) (us :: List U) (as :: List U) -> substUs c s (substParamsUs us as) :~: substParamsUs (substUs c s us) as
substSubstParamsUs _ _ _ [] = Refl
substSubstParamsUs c s us (a : as) = case substSubstParamsU c s us a of
    Refl -> case substSubstParamsUs c s us as of Refl -> Refl

{- | Cancel the shift in the embedding by induction on the original term.
The continuation consumes the equality in either orientation.
At each binder, check the shift of the replacement.
This keeps the demand on the replacement even when the body ignores it.
-}
cancelShiftU :: forall r. foreach (c :: Nat) (s :: U) (t :: U) -> (toDescU (substU c s (shiftU c t)) :~: toDescU t -> r) -> r
cancelShiftU c _ (UVar x) done = case thickShiftVar c x of Refl -> done Refl
cancelShiftU _ _ (UVisibility _) done = done Refl
cancelShiftU _ _ (ULit _) done = done Refl
cancelShiftU c s (ULam b) done = case toShiftU Zero s of Refl -> cancelShiftU (Succ c) (shiftU Zero s) b (\Refl -> done Refl)
cancelShiftU c s (UPack w x) done = cancelShiftU c s w (\Refl -> cancelShiftU c s x (\Refl -> done Refl))
cancelShiftU c s (UOpen p b) done = cancelShiftU c s p (\Refl -> case toShiftU Zero s of Refl -> case toShiftU Zero (shiftU Zero s) of Refl -> cancelShiftU (Succ (Succ c)) (shiftU Zero (shiftU Zero s)) b (\Refl -> done Refl))
cancelShiftU c s (UIntAdd _ f a) done = cancelShiftU c s f (\Refl -> cancelShiftU c s a (\Refl -> done Refl))
cancelShiftU c s (UPrimOp1 _ _ a) done = cancelShiftU c s a (\Refl -> done Refl)
cancelShiftU c s (UPrimOp2 _ _ f a) done = cancelShiftU c s f (\Refl -> cancelShiftU c s a (\Refl -> done Refl))
cancelShiftU c s (UUSum _ a) done = cancelShiftU c s a (\Refl -> done Refl)
cancelShiftU c s (UCaseUSum scr alts) done = cancelShiftU c s scr (\Refl -> cancelShiftUs c s alts (\Refl -> done Refl))
cancelShiftU c s (UApp f a) done = cancelShiftU c s f (\Refl -> cancelShiftU c s a (\Refl -> done Refl))
cancelShiftU c s (UCon _ _ as) done = cancelShiftUs c s as (\Refl -> done Refl)
cancelShiftU c s (UNode _ _ as) done = cancelShiftUs c s as (\Refl -> done Refl)
cancelShiftU c s (UTyApp f a) done = cancelShiftU c s f (\Refl -> cancelShiftU c s a (\Refl -> done Refl))
cancelShiftU c s (UBind b) done = case toShiftU Zero s of Refl -> cancelShiftU (Succ c) (shiftU Zero s) b (\Refl -> done Refl)
cancelShiftU c s (UNom a) done = cancelShiftU c s a (\Refl -> done Refl)
cancelShiftU c s (UCase scr alts) done = cancelShiftU c s scr (\Refl -> cancelShiftUs c s alts (\Refl -> done Refl))
cancelShiftU c s (UCaseLit scr _ alts def) done = cancelShiftU c s scr (\Refl -> case toShiftU Zero s of Refl -> cancelShiftUs (Succ c) (shiftU Zero s) alts (\Refl -> cancelShiftU (Succ c) (shiftU Zero s) def (\Refl -> done Refl)))
cancelShiftU c s (UCaseR scr alts) done = cancelShiftU c s scr (\Refl -> cancelShiftUs c s alts (\Refl -> done Refl))
cancelShiftU c s (UFam _ args) done = cancelShiftUs c s args (\Refl -> done Refl)
cancelShiftU c s (UFix b) done = case toShiftU Zero s of Refl -> cancelShiftU (Succ c) (shiftU Zero s) b (\Refl -> done Refl)

-- | Cancel the shift on each term of an embedded list.
cancelShiftUs :: forall r. foreach (c :: Nat) (s :: U) (ts :: List U) -> (toDescUs (substUs c s (shiftUs c ts)) :~: toDescUs ts -> r) -> r
cancelShiftUs _ _ [] done = done Refl
cancelShiftUs c s (t : ts) done = cancelShiftU c s t (\Refl -> cancelShiftUs c s ts (\Refl -> done Refl))

-- | A substitution at a fresh variable cancels a shift.
substShiftU :: foreach (c :: Nat) (s :: U) (t :: U) -> substU c s (shiftU c t) :~: t
substShiftU c s t = toDescUInj (substU c s (shiftU c t)) t (cancelShiftU c s t (\eq -> eq))

-- | 'substShiftU' on each term of a list.
substShiftUs :: foreach (c :: Nat) (s :: U) (t :: List U) -> substUs c s (shiftUs c t) :~: t
substShiftUs _ _ [] = Refl
substShiftUs c s (x : xs) = case substShiftU c s x of
    Refl -> case substShiftUs c s xs of Refl -> Refl

-- | Two shifts commute: for @i <= c@.
shiftShiftU ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: U) ->
    shiftU (Succ c) (shiftU i t) :~: shiftU i (shiftU c t)
shiftShiftU le (UVar x) = case shiftVarShiftVarE le x of Refl -> Refl
shiftShiftU _ (UVisibility _) = Refl
shiftShiftU _ (ULit _) = Refl
shiftShiftU le (ULam x) = case shiftShiftU (LESucc le) x of Refl -> Refl
shiftShiftU le (UPack w x) = case shiftShiftU le w of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UOpen p x) = case shiftShiftU le p of Refl -> case shiftShiftU (LESucc (LESucc le)) x of Refl -> Refl
shiftShiftU le (UIntAdd _ f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UPrimOp1 _ _ x) = case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UPrimOp2 _ _ f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UUSum _ x) = case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UCaseUSum s alts) = case shiftShiftU le s of Refl -> case shiftShiftUs le alts of Refl -> Refl
shiftShiftU le (UApp f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UCon _ _ as) = case shiftShiftUs le as of Refl -> Refl
shiftShiftU le (UNode _ _ as) = case shiftShiftUs le as of Refl -> Refl
shiftShiftU le (UTyApp f x) = case shiftShiftU le f of Refl -> case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UBind x) = case shiftShiftU (LESucc le) x of Refl -> Refl
shiftShiftU le (UNom x) = case shiftShiftU le x of Refl -> Refl
shiftShiftU le (UCase s alts) = case shiftShiftU le s of Refl -> case shiftShiftUs le alts of Refl -> Refl
shiftShiftU le (UCaseLit s _ alts def) = case shiftShiftU le s of
    Refl -> case shiftShiftUs (LESucc le) alts of Refl -> case shiftShiftU (LESucc le) def of Refl -> Refl
shiftShiftU le (UCaseR s alts) = case shiftShiftU le s of Refl -> case shiftShiftUs le alts of Refl -> Refl
shiftShiftU le (UFam _ args) = case shiftShiftUs le args of Refl -> Refl
shiftShiftU le (UFix x) = case shiftShiftU (LESucc le) x of Refl -> Refl

-- | 'shiftShiftU' on each term of a list.
shiftShiftUs ::
    forall (i :: Nat) (c :: Nat).
    LE i c ->
    foreach (t :: List U) ->
    shiftUs (Succ c) (shiftUs i t) :~: shiftUs i (shiftUs c t)
shiftShiftUs _ [] = Refl
shiftShiftUs le (x : xs) = case shiftShiftU le x of
    Refl -> case shiftShiftUs le xs of Refl -> Refl

-- | Structural induction for 'shiftSubstU'. See Note [Commutation in the erased syntax].
commuteShiftU ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: U) ->
    substU (Succ c) (shiftU i s) (shiftU i t) :~: shiftU i (substU c s t)
commuteShiftU i c le s (UVar x) = shiftSubstVarU x i c le s (tri x c) (dich i x)
commuteShiftU _ _ _ _ (UVisibility _) = Refl
commuteShiftU _ _ _ _ (ULit _) = Refl
commuteShiftU i c le s (ULam a0) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case commuteShiftU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a0 of Refl -> Refl
commuteShiftU i c le s (UPack a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftU i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UOpen a0 a1) = case commuteShiftU i c le s a0 of
    Refl -> case shiftShiftU (LEZero :: LE Zero i) s of
        Refl -> case shiftShiftU (LEZero :: LE Zero (Succ i)) (shiftU Zero s) of
            Refl -> case commuteShiftU (Succ (Succ i)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftU Zero (shiftU Zero s)) a1 of Refl -> Refl
commuteShiftU i c le s (UIntAdd _ a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftU i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UPrimOp2 _ _ a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftU i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UApp a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftU i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UCon _ _ a2) = case commuteShiftUs i c le s a2 of Refl -> Refl
commuteShiftU i c le s (UNode _ _ a2) = case commuteShiftUs i c le s a2 of Refl -> Refl
commuteShiftU i c le s (UTyApp a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftU i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UBind a0) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case commuteShiftU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a0 of Refl -> Refl
commuteShiftU i c le s (UPrimOp1 _ _ a0) = case commuteShiftU i c le s a0 of Refl -> Refl
commuteShiftU i c le s (UUSum _ a0) = case commuteShiftU i c le s a0 of Refl -> Refl
commuteShiftU i c le s (UNom a0) = case commuteShiftU i c le s a0 of Refl -> Refl
commuteShiftU i c le s (UCaseUSum a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftUs i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UCase a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftUs i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UCaseLit a0 _ a2 a3) = case commuteShiftU i c le s a0 of
    Refl -> case shiftShiftU (LEZero :: LE Zero i) s of
        Refl -> case commuteShiftUs (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a2 of
            Refl -> case commuteShiftU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a3 of Refl -> Refl
commuteShiftU i c le s (UCaseR a0 a1) = case commuteShiftU i c le s a0 of Refl -> case commuteShiftUs i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UFam _ a1) = case commuteShiftUs i c le s a1 of Refl -> Refl
commuteShiftU i c le s (UFix a0) = case shiftShiftU (LEZero :: LE Zero i) s of
    Refl -> case commuteShiftU (Succ i) (Succ c) (LESucc le) (shiftU Zero s) a0 of Refl -> Refl

-- | 'commuteShiftU' on each term of a list.
commuteShiftUs ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: List U) ->
    substUs (Succ c) (shiftU i s) (shiftUs i t) :~: shiftUs i (substUs c s t)
commuteShiftUs _ _ _ _ [] = Refl
commuteShiftUs i c le s (x : xs) = case commuteShiftU i c le s x of Refl -> case commuteShiftUs i c le s xs of Refl -> Refl

-- | A shift commutes with a substitution above it: for @i <= c@.
shiftSubstU ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: U) ->
    substU (Succ c) (shiftU i s) (shiftU i t) :~: shiftU i (substU c s t)
shiftSubstU i c le s t =
    toDescUInj (substU (Succ c) (shiftU i s) (shiftU i t)) (shiftU i (substU c s t)) $
        case commuteShiftU i c le s t of
            Refl -> case toShiftU i s of Refl -> Refl

-- | 'shiftSubstU' on each term of a list.
shiftSubstUs ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) (t :: List U) ->
    substUs (Succ c) (shiftU i s) (shiftUs i t) :~: shiftUs i (substUs c s t)
shiftSubstUs _ _ _ _ [] = Refl
shiftSubstUs i c le s (x : xs) = case shiftSubstU i c le s x of
    Refl -> case shiftSubstUs i c le s xs of Refl -> Refl

-- | Structural induction for 'shiftInstU'. See Note [Commutation in the erased syntax].
shiftInstDesc ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: U) ->
    toDescU (shiftU c (substU j t b)) :~: toDescU (substU j (shiftU c t) (shiftU (Succ c) b))
shiftInstDesc j c le t (UVar x) = case shiftInstVarU x j c le t (tri x j) of Refl -> Refl
shiftInstDesc _ _ _ _ (UVisibility _) = Refl
shiftInstDesc _ _ _ _ (ULit _) = Refl
shiftInstDesc j c le t (ULam a0) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a0 of Refl -> Refl
shiftInstDesc j c le t (UPack a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDesc j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UOpen a0 a1) = case shiftInstDesc j c le t a0 of
    Refl -> case shiftShiftU (LEZero :: LE Zero c) t of
        Refl -> case shiftShiftU (LEZero :: LE Zero (Succ c)) (shiftU Zero t) of
            Refl -> case shiftInstDesc (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftU Zero (shiftU Zero t)) a1 of Refl -> Refl
shiftInstDesc j c le t (UIntAdd _ a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDesc j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UPrimOp2 _ _ a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDesc j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UApp a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDesc j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UCon _ _ a2) = case shiftInstDescs j c le t a2 of Refl -> Refl
shiftInstDesc j c le t (UNode _ _ a2) = case shiftInstDescs j c le t a2 of Refl -> Refl
shiftInstDesc j c le t (UTyApp a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDesc j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UBind a0) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a0 of Refl -> Refl
shiftInstDesc j c le t (UPrimOp1 _ _ a0) = case shiftInstDesc j c le t a0 of Refl -> Refl
shiftInstDesc j c le t (UUSum _ a0) = case shiftInstDesc j c le t a0 of Refl -> Refl
shiftInstDesc j c le t (UNom a0) = case shiftInstDesc j c le t a0 of Refl -> Refl
shiftInstDesc j c le t (UCaseUSum a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDescs j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UCase a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDescs j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UCaseLit a0 _ a2 a3) = case shiftInstDesc j c le t a0 of
    Refl -> case shiftShiftU (LEZero :: LE Zero c) t of
        Refl -> case shiftInstDescs (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a2 of
            Refl -> case shiftInstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a3 of Refl -> Refl
shiftInstDesc j c le t (UCaseR a0 a1) = case shiftInstDesc j c le t a0 of Refl -> case shiftInstDescs j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UFam _ a1) = case shiftInstDescs j c le t a1 of Refl -> Refl
shiftInstDesc j c le t (UFix a0) = case shiftShiftU (LEZero :: LE Zero c) t of
    Refl -> case shiftInstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero t) a0 of Refl -> Refl

-- | 'shiftInstDesc' on each term of a list.
shiftInstDescs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: List U) ->
    toDescUs (shiftUs c (substUs j t b)) :~: toDescUs (substUs j (shiftU c t) (shiftUs (Succ c) b))
shiftInstDescs _ _ _ _ [] = Refl
shiftInstDescs j c le t (x : xs) = case shiftInstDesc j c le t x of Refl -> case shiftInstDescs j c le t xs of Refl -> Refl

-- | A shift above a substitution moves into it: for @j <= c@.
shiftInstU ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: U) ->
    shiftU c (substU j t b) :~: substU j (shiftU c t) (shiftU (Succ c) b)
shiftInstU j c le t b =
    toDescUInj (shiftU c (substU j t b)) (substU j (shiftU c t) (shiftU (Succ c) b)) $
        case toShiftU c (substU j t b) of
            Refl -> case toShiftU c t of
                Refl -> shiftInstDesc j c le t b

-- | 'shiftInstU' on each term of a list.
shiftInstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) (b :: List U) ->
    shiftUs c (substUs j t b) :~: substUs j (shiftU c t) (shiftUs (Succ c) b)
shiftInstUs _ _ _ _ [] = Refl
shiftInstUs j c le t (x : xs) = case shiftInstU j c le t x of
    Refl -> case shiftInstUs j c le t xs of Refl -> Refl

-- | Lift a substitution below a binder. This is also the next lift in a package opening.
liftSubstU ::
    foreach (c :: Nat) (s :: U) (t :: U) ->
    substU (Succ c) (shiftU Zero s) (shiftU Zero t) :~: shiftU Zero (substU c s t)
-- Keep this boundary for total-proof erasure. Inlining exposes the
-- additional order witness and changes demand on unused replacements.
{-# NOINLINE liftSubstU #-}
liftSubstU c s t = commuteShiftU Zero c LEZero s t

-- | Structural induction for 'substSubstU'. See Note [Commutation in the erased syntax].
substSubstDesc ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: U) ->
    toDescU (substU c s (substU j t b)) :~: toDescU (substU j (substU c s t) (substU (Succ c) (shiftU j s) b))
substSubstDesc j c le s t (UVar x) = case substSubstVarU x j c le s t (tri x j) of Refl -> Refl
substSubstDesc _ _ _ _ _ (UVisibility _) = Refl
substSubstDesc _ _ _ _ _ (ULit _) = Refl
substSubstDesc j c le s t (ULam a0) = case toShiftU Zero s of
    Refl -> case commuteShiftU Zero c LEZero s t of
        Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
            Refl -> case substSubstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a0 of Refl -> Refl
substSubstDesc j c le s t (UPack a0 a1) = case substSubstDesc j c le s t a0 of Refl -> case substSubstDesc j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UOpen a0 a1) = case substSubstDesc j c le s t a0 of
    Refl -> case toShiftU Zero s of
        Refl -> case commuteShiftU Zero c LEZero s t of
            Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
                Refl -> case liftSubstU (Succ c) (shiftU Zero s) (shiftU Zero t) of
                    Refl -> case shiftShiftU (LEZero :: LE Zero (Succ j)) (shiftU Zero s) of
                        Refl -> case substSubstDesc (Succ (Succ j)) (Succ (Succ c)) (LESucc (LESucc le)) (shiftU Zero (shiftU Zero s)) (shiftU Zero (shiftU Zero t)) a1 of Refl -> Refl
substSubstDesc j c le s t (UIntAdd _ a0 a1) = case substSubstDesc j c le s t a0 of
    Refl -> case substSubstDesc j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UPrimOp2 _ _ a0 a1) = case substSubstDesc j c le s t a0 of
    Refl -> case substSubstDesc j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UApp a0 a1) = case substSubstDesc j c le s t a0 of Refl -> case substSubstDesc j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UCon _ _ a2) = case substSubstDescs j c le s t a2 of Refl -> Refl
substSubstDesc j c le s t (UNode _ _ a2) = case substSubstDescs j c le s t a2 of Refl -> Refl
substSubstDesc j c le s t (UTyApp a0 a1) = case substSubstDesc j c le s t a0 of Refl -> case substSubstDesc j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UBind a0) = case toShiftU Zero s of
    Refl -> case commuteShiftU Zero c LEZero s t of
        Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
            Refl -> case substSubstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a0 of Refl -> Refl
substSubstDesc j c le s t (UPrimOp1 _ _ a0) = case substSubstDesc j c le s t a0 of Refl -> Refl
substSubstDesc j c le s t (UUSum _ a0) = case substSubstDesc j c le s t a0 of Refl -> Refl
substSubstDesc j c le s t (UNom a0) = case substSubstDesc j c le s t a0 of Refl -> Refl
substSubstDesc j c le s t (UCaseUSum a0 a1) = case substSubstDesc j c le s t a0 of
    Refl -> case substSubstDescs j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UCase a0 a1) = case substSubstDesc j c le s t a0 of Refl -> case substSubstDescs j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UCaseLit a0 _ a2 a3) = case substSubstDesc j c le s t a0 of
    Refl -> case toShiftU Zero s of
        Refl -> case commuteShiftU Zero c LEZero s t of
            Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
                Refl -> case substSubstDescs (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a2 of
                    Refl -> case substSubstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a3 of Refl -> Refl
substSubstDesc j c le s t (UCaseR a0 a1) = case substSubstDesc j c le s t a0 of Refl -> case substSubstDescs j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UFam _ a1) = case substSubstDescs j c le s t a1 of Refl -> Refl
substSubstDesc j c le s t (UFix a0) = case toShiftU Zero s of
    Refl -> case commuteShiftU Zero c LEZero s t of
        Refl -> case shiftShiftU (LEZero :: LE Zero j) s of
            Refl -> case substSubstDesc (Succ j) (Succ c) (LESucc le) (shiftU Zero s) (shiftU Zero t) a0 of Refl -> Refl

-- | 'substSubstDesc' on each term of a list.
substSubstDescs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: List U) ->
    toDescUs (substUs c s (substUs j t b)) :~: toDescUs (substUs j (substU c s t) (substUs (Succ c) (shiftU j s) b))
substSubstDescs _ _ _ _ _ [] = Refl
substSubstDescs j c le s t (x : xs) = case substSubstDesc j c le s t x of Refl -> case substSubstDescs j c le s t xs of Refl -> Refl

-- | Two substitutions commute: for @j <= c@.
substSubstU ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: U) ->
    substU c s (substU j t b) :~: substU j (substU c s t) (substU (Succ c) (shiftU j s) b)
substSubstU j c le s t b =
    toDescUInj (substU c s (substU j t b)) (substU j (substU c s t) (substU (Succ c) (shiftU j s) b)) $
        case substSubstDesc j c le s t b of
            Refl -> case liftSubstU c s t of
                Refl -> case toShiftU j s of Refl -> Refl

-- | 'substSubstU' on each term of a list.
substSubstUs ::
    foreach (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) (b :: List U) ->
    substUs c s (substUs j t b) :~: substUs j (substU c s t) (substUs (Succ c) (shiftU j s) b)
substSubstUs _ _ _ _ _ [] = Refl
substSubstUs j c le s t (x : xs) = case substSubstU j c le s t x of
    Refl -> case substSubstUs j c le s t xs of Refl -> Refl

-- | The variable case of 'shiftSubstU'.
shiftSubstVarU ::
    foreach (x :: Nat) (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (s :: U) ->
    Tri x c ->
    Dich i x ->
    substVarU (shiftU i s) (thick (Succ c) (shiftVar i x)) :~: shiftU i (substVarU s (thick c x))
shiftSubstVarU x i c _ _ (TriLt xc) (DichGt xi) = case thickLt c x xc of
    Refl -> case shiftVarLt i x xi of
        Refl -> case thickLt (Succ c) x (ltSuccR xc) of
            Refl -> Refl
shiftSubstVarU x i c _ _ (TriLt xc) (DichLe ix) = case thickLt c x xc of
    Refl -> case shiftVarGe i x ix of
        Refl -> case thickLt (Succ c) (Succ x) (LESucc xc) of
            Refl -> Refl
shiftSubstVarU _ i c le _ (TriEq Refl) _ = case thickEq c of
    Refl -> case shiftVarGe i c le of
        Refl -> case thickEq (Succ c) of
            Refl -> Refl
shiftSubstVarU _ i c le _ (TriGt y Refl cy) _ = case thickGt c y cy of
    Refl -> case shiftVarGe i y (leTrans le cy) of
        Refl -> case shiftVarGe i (Succ y) (leSuccR (leTrans le cy)) of
            Refl -> case thickGt (Succ c) (Succ y) (LESucc cy) of
                Refl -> Refl

-- | The variable case of 'shiftInstU'.
shiftInstVarU ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (t :: U) ->
    Tri x j ->
    shiftU c (substVarU t (thick j x)) :~: substVarU (shiftU c t) (thick j (shiftVar (Succ c) x))
shiftInstVarU x j c le _ (TriLt xj) = case thickLt j x xj of
    Refl -> case shiftVarLt c x (ltLeTrans xj le) of
        Refl -> case shiftVarLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
shiftInstVarU _ j c le _ (TriEq Refl) = case thickEq j of
    Refl -> case shiftVarLt (Succ c) j (leToLtSucc le) of
        Refl -> Refl
shiftInstVarU _ j c _ _ (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> case thickGt j (shiftVar c y) (leTrans jy (leShiftVar c y)) of
        Refl -> Refl

-- | The variable case of 'substSubstU'.
substSubstVarU ::
    foreach (x :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) ->
    Tri x j ->
    substU c s (substVarU t (thick j x))
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) x))
substSubstVarU x j c le _ _ (TriLt xj) = case thickLt j x xj of
    Refl -> case thickLt c x (ltLeTrans xj le) of
        Refl -> case thickLt (Succ c) x (ltSuccR (ltLeTrans xj le)) of
            Refl -> Refl
substSubstVarU _ j c le _ _ (TriEq Refl) = case thickEq j of
    Refl -> case thickLt (Succ c) j (leToLtSucc le) of
        Refl -> Refl
substSubstVarU _ j c le s t (TriGt y Refl jy) = case thickGt j y jy of
    Refl -> substSubstAboveU y j c le s t jy (tri y c)

-- | The case @x = y + 1@ with @j <= y@ of 'substSubstVarU'.
substSubstAboveU ::
    foreach (y :: Nat) (j :: Nat) (c :: Nat) ->
    LE j c ->
    foreach (s :: U) (t :: U) ->
    LE j y ->
    Tri y c ->
    substU c s (UVar y)
        :~: substU j (substU c s t) (substVarU (shiftU j s) (thick (Succ c) (Succ y)))
substSubstAboveU y j c _ _ _ jy (TriLt yc) = case thickLt c y yc of
    Refl -> case thickLt (Succ c) (Succ y) (LESucc yc) of
        Refl -> case thickGt j y jy of
            Refl -> Refl
substSubstAboveU _ j c _ s t _ (TriEq Refl) = case thickEq c of
    Refl -> case thickEq (Succ c) of
        Refl ->
            toDescUInj
                s
                (substU j (substU c s t) (shiftU j s))
                (cancelShiftU j (substU c s t) s sym)
substSubstAboveU _ j c le _ _ _ (TriGt z Refl cz) = case thickGt c z cz of
    Refl -> case thickGt (Succ c) (Succ z) (LESucc cz) of
        Refl -> case thickGt j z (leTrans le cz) of
            Refl -> Refl

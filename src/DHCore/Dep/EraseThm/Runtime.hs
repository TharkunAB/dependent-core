{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Runtime terms and their de Bruijn operations.
module DHCore.Dep.EraseThm.Runtime (
    eraseNativeSolo (..),
    rApplyArgs (..),
    eraseNativeUTuple (..),
    RIntSource (..),
    intOfR (..),
    intSourceR,
    RLitSource (..),
    litOfR (..),
    litSourceR,
    RTerm (..),
    shiftRTerm (..),
    shiftRTerms (..),
    substRVar (..),
    substRTerm (..),
    substRTerms (..),
) where

import DHCore.Dep.Prim (PrimLit (..), Signed)
import DHCore.Dep.Prim.IntAdd (IntWidth)
import DHCore.Dep.Prim.Ops (PrimOp1, PrimOp2)
import DHCore.Dep.Syntax (SlotTag)
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

-- | Runtime terms of the type-erased calculus (no types, coercions, or casts).
data RTerm
    = RVar Nat
    | RLam RTerm
    | RApp RTerm RTerm
    | RBox RTerm
    | RUnbox RTerm
    | RCoLam RTerm
    | RCoApp RTerm
    | RCon Nat Nat (List SlotTag) (List RTerm)
    | RCase RTerm (List RTerm)
    | RCaseR RTerm (List RTerm)
    | RLet RTerm RTerm
    | RFix RTerm
    | RIntAdd IntWidth RTerm RTerm
    | RPrimOp1 IntWidth PrimOp1 RTerm
    | RPrimOp2 IntWidth PrimOp2 RTerm RTerm
    | RCaseLit RTerm (List PrimLit) (List RTerm) RTerm
    | RLit PrimLit
    | RAbsurd
    deriving (Eq, Show)

-- | Read an Int literal without evaluating its term.
intOfR :: RTerm -> Maybe Signed
intOfR (RLit (LInt n)) = Just n
intOfR _ = Nothing

-- | Decide whether an operand has already reached its Int literal.
type RIntSource :: RTerm -> Type
data RIntSource u where
    RSourceInt :: RIntSource (RLit (LInt n))
    RSourceOther :: intOfR u :~: Nothing -> RIntSource u

-- | Inspect the operand head before developing its subterms.
intSourceR :: foreach (u :: RTerm) -> RIntSource u
intSourceR (RLit (LInt _)) = RSourceInt
intSourceR (RVar _) = RSourceOther Refl
intSourceR (RLit (LChar _)) = RSourceOther Refl
intSourceR (RLit (LWord _)) = RSourceOther Refl
intSourceR (RLit (LFloat _)) = RSourceOther Refl
intSourceR (RLit (LDouble _)) = RSourceOther Refl
intSourceR (RLit (LBigNat _)) = RSourceOther Refl
intSourceR (RLit LUnit) = RSourceOther Refl
intSourceR (RLit (LAddr _)) = RSourceOther Refl
intSourceR (RLit (LInt8 _)) = RSourceOther Refl
intSourceR (RLit (LInt16 _)) = RSourceOther Refl
intSourceR (RLit (LInt32 _)) = RSourceOther Refl
intSourceR (RLit (LInt64 _)) = RSourceOther Refl
intSourceR (RLit (LWord8 _)) = RSourceOther Refl
intSourceR (RLit (LWord16 _)) = RSourceOther Refl
intSourceR (RLit (LWord32 _)) = RSourceOther Refl
intSourceR (RLit (LWord64 _)) = RSourceOther Refl
intSourceR (RLam _) = RSourceOther Refl
intSourceR (RApp _ _) = RSourceOther Refl
intSourceR (RBox _) = RSourceOther Refl
intSourceR (RUnbox _) = RSourceOther Refl
intSourceR (RCoLam _) = RSourceOther Refl
intSourceR (RCoApp _) = RSourceOther Refl
intSourceR (RCon _ _ _ _) = RSourceOther Refl
intSourceR (RCase _ _) = RSourceOther Refl
intSourceR (RCaseR _ _) = RSourceOther Refl
intSourceR (RLet _ _) = RSourceOther Refl
intSourceR (RFix _) = RSourceOther Refl
intSourceR (RCaseLit _ _ _ _) = RSourceOther Refl
intSourceR (RIntAdd _ _ _) = RSourceOther Refl
intSourceR (RPrimOp1 _ _ _) = RSourceOther Refl
intSourceR (RPrimOp2 _ _ _ _) = RSourceOther Refl
intSourceR RAbsurd = RSourceOther Refl

-- | Read any primitive literal without evaluating its term.
litOfR :: RTerm -> Maybe PrimLit
litOfR (RLit l) = Just l
litOfR _ = Nothing

-- | Decide whether an operand has already reached a primitive literal.
type RLitSource :: RTerm -> Type
data RLitSource u where
    RSourceLit :: RLitSource (RLit l)
    RSourceNotLit :: litOfR u :~: Nothing -> RLitSource u

-- | Inspect the operand head before developing its subterms.
litSourceR :: foreach (u :: RTerm) -> RLitSource u
litSourceR (RLit _) = RSourceLit
litSourceR (RVar _) = RSourceNotLit Refl
litSourceR (RLam _) = RSourceNotLit Refl
litSourceR (RApp _ _) = RSourceNotLit Refl
litSourceR (RBox _) = RSourceNotLit Refl
litSourceR (RUnbox _) = RSourceNotLit Refl
litSourceR (RCoLam _) = RSourceNotLit Refl
litSourceR (RCoApp _) = RSourceNotLit Refl
litSourceR (RCon _ _ _ _) = RSourceNotLit Refl
litSourceR (RCase _ _) = RSourceNotLit Refl
litSourceR (RCaseR _ _) = RSourceNotLit Refl
litSourceR (RLet _ _) = RSourceNotLit Refl
litSourceR (RFix _) = RSourceNotLit Refl
litSourceR (RCaseLit _ _ _ _) = RSourceNotLit Refl
litSourceR (RIntAdd _ _ _) = RSourceNotLit Refl
litSourceR (RPrimOp1 _ _ _) = RSourceNotLit Refl
litSourceR (RPrimOp2 _ _ _ _) = RSourceNotLit Refl
litSourceR RAbsurd = RSourceNotLit Refl

-- | A ready singleton supplies its lazy field to its selected branch.
eraseNativeSolo :: RTerm -> RTerm
eraseNativeSolo field = RLam (RApp (RVar Zero) (shiftRTerm Zero field))

-- | Apply a runtime term to a list of argument terms left-to-right.
rApplyArgs :: RTerm -> List RTerm -> RTerm
rApplyArgs f [] = f
rApplyArgs f (a : as) = rApplyArgs (RApp f a) as

-- | A ready unboxed tuple supplies its fields left-to-right to its selected branch.
eraseNativeUTuple :: List RTerm -> RTerm
eraseNativeUTuple fields = RLam (rApplyArgs (RVar Zero) (shiftRTerms Zero fields))

-- | Shift free runtime variables at or above cutoff @c@ by one.
shiftRTerm :: Nat -> RTerm -> RTerm
shiftRTerm c (RVar x) = RVar (shiftVar c x)
shiftRTerm c (RLam b) = RLam (shiftRTerm (Succ c) b)
shiftRTerm c (RIntAdd w f e) = RIntAdd w (shiftRTerm c f) (shiftRTerm c e)
shiftRTerm c (RPrimOp1 w op e) = RPrimOp1 w op (shiftRTerm c e)
shiftRTerm c (RPrimOp2 w op f e) = RPrimOp2 w op (shiftRTerm c f) (shiftRTerm c e)
shiftRTerm c (RApp f e) = RApp (shiftRTerm c f) (shiftRTerm c e)
shiftRTerm c (RBox b) = RBox (shiftRTerm (Succ c) b)
shiftRTerm c (RUnbox e) = RUnbox (shiftRTerm c e)
shiftRTerm c (RCoLam b) = RCoLam (shiftRTerm (Succ c) b)
shiftRTerm c (RCoApp e) = RCoApp (shiftRTerm c e)
shiftRTerm c (RCon d i ord es) = RCon d i ord (shiftRTerms c es)
shiftRTerm c (RCase e alts) = RCase (shiftRTerm c e) (shiftRTerms c alts)
shiftRTerm c (RCaseR e alts) = RCaseR (shiftRTerm c e) (shiftRTerms c alts)
shiftRTerm c (RLet e b) = RLet (shiftRTerm c e) (shiftRTerm (Succ c) b)
shiftRTerm c (RFix e) = RFix (shiftRTerm (Succ c) e)
shiftRTerm c (RCaseLit e keys arms def) = RCaseLit (shiftRTerm c e) keys (shiftRTerms (Succ c) arms) (shiftRTerm (Succ c) def)
shiftRTerm _ (RLit l) = RLit l
shiftRTerm _ RAbsurd = RAbsurd

-- | Shift each runtime term of a list.
shiftRTerms :: Nat -> List RTerm -> List RTerm
shiftRTerms _ [] = []
shiftRTerms c (e : es) = shiftRTerm c e : shiftRTerms c es

-- | Runtime substitution at one variable occurrence.
substRVar :: RTerm -> Maybe Nat -> RTerm
substRVar s Nothing = s
substRVar _ (Just y) = RVar y

-- | Substitute @s@ for de Bruijn index @c@ in a runtime term.
substRTerm :: Nat -> RTerm -> RTerm -> RTerm
substRTerm c s (RVar x) = substRVar s (thick c x)
substRTerm c s (RLam b) = RLam (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RIntAdd w f e) = RIntAdd w (substRTerm c s f) (substRTerm c s e)
substRTerm c s (RPrimOp1 w op e) = RPrimOp1 w op (substRTerm c s e)
substRTerm c s (RPrimOp2 w op f e) = RPrimOp2 w op (substRTerm c s f) (substRTerm c s e)
substRTerm c s (RApp f e) = RApp (substRTerm c s f) (substRTerm c s e)
substRTerm c s (RBox b) = RBox (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RUnbox e) = RUnbox (substRTerm c s e)
substRTerm c s (RCoLam b) = RCoLam (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RCoApp e) = RCoApp (substRTerm c s e)
substRTerm c s (RCon d i ord es) = RCon d i ord (substRTerms c s es)
substRTerm c s (RCase e alts) = RCase (substRTerm c s e) (substRTerms c s alts)
substRTerm c s (RCaseR e alts) = RCaseR (substRTerm c s e) (substRTerms c s alts)
substRTerm c s (RLet e b) = RLet (substRTerm c s e) (substRTerm (Succ c) (shiftRTerm Zero s) b)
substRTerm c s (RFix e) = RFix (substRTerm (Succ c) (shiftRTerm Zero s) e)
substRTerm c s (RCaseLit e keys arms def) = RCaseLit (substRTerm c s e) keys (substRTerms (Succ c) (shiftRTerm Zero s) arms) (substRTerm (Succ c) (shiftRTerm Zero s) def)
substRTerm _ _ (RLit l) = RLit l
substRTerm _ _ RAbsurd = RAbsurd

-- | Substitute @s@ for index @c@ in each runtime term of a list.
substRTerms :: Nat -> RTerm -> List RTerm -> List RTerm
substRTerms _ _ [] = []
substRTerms c s (e : es) = substRTerm c s e : substRTerms c s es

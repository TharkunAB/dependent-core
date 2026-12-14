{-# LANGUAGE DependentTypes #-}

-- | The ordered equations of one type family in the signature.
module DHCore.Dep.Family.Equation (
    FamilyRule (..),
    paramPatTy (..),
    paramPatTys (..),
    patternArgs (..),
    patternArgsFrom (..),
    nextVar (..),
    remainingVars (..),
    consistentRules (..),
    executableRules (..),
) where

import DHCore.Dep.Family.Pattern (FamilyMode (..), FamilyPat (..), ParamPat (..))
import DHCore.Dep.Syntax (Expr (..), Kind, Ty (..), tConApp (..))
import Data.Nat.Dependent (Nat (..), eqNat (..), minus (..))
import GHC.List (List)

{- | Store the kinds of the captured variables, the saturated patterns and the result.
Bind the captures in pattern order. The rightmost capture has index zero.
-}
data FamilyRule = MkFamilyRule (List Kind) (List FamilyPat) Ty
    deriving (Eq, Show)

-- | Construct the LHS with one distinct de Bruijn variable for each capture.
patternArgs :: Nat -> List FamilyPat -> List Ty
patternArgs n ps = patternArgsFrom (nextVar n ps) ps

-- | Draw captures from the high end of the remaining index range.
patternArgsFrom :: Nat -> List FamilyPat -> List Ty
patternArgsFrom _ [] = []
patternArgsFrom n (p : ps) = patternTy n p : patternArgsFrom (remainingVars n p) ps

{- Note [Promoted family patterns]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Reconstruct a promoted family pattern with its binder-free parameter type
patterns (scoped in the branch capture telescope). KPro checks the
declaration, constructor, parameter kinds, and instantiated field kinds
when WfFamilyRules or WfIdxFamilyRules checks this LHS. The erased matcher
observes the declaration, tag, and fields. Erasure discards the parameter
arguments of TPro.
-}

{- Note [Repeated pattern variables]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A 'Repeat' pattern reuses a capture variable that an earlier 'Capture'
binds in the same rule telescope. In typed syntax, 'patternTy' emits
'TVar' at that de Bruijn index, so 'WfFamilyRules', 'WfIdxFamilyRules',
'CFamily', and 'CFamilyIdx' enforce exact type equality between every
repeated occurrence and its binding capture.

In erased matching ('DHCore.Dep.Family.Match' and 'DHCore.Dep.Par'),
'Repeat' acts as a linear wildcard that binds no capture and causes no
rigid mismatch. This preserves left-linearity of erased parallel
reduction ('ParNom') and its diamond property ('triangleNom'), while
'consistentRules' still requires open equations to be pairwise apart
through rigid constructor heads alone.
-}

-- | Reconstruct one binder-free parameter type inside a promoted pattern.
paramPatTy :: ParamPat -> Ty
paramPatTy (PVar x) = TVar x
paramPatTy (PCon d ps) = tConApp d (paramPatTys ps)
paramPatTy (PApp f a) = TApp (paramPatTy f) (paramPatTy a)
paramPatTy (PArr tm mf mp a b) = TArr tm (paramPatTy mf) (paramPatTy mp) (paramPatTy a) (paramPatTy b)
paramPatTy (PMatch flag) = TTm (EMatch flag)
paramPatTy PMultOne = TMultOne
paramPatTy PMultMany = TMultMany
paramPatTy (PFam f ps) = TFam f (paramPatTys ps)
paramPatTy (PPromoted d i ts fs) = TPro d i (paramPatTys ts) (paramPatTys fs)

-- | Reconstruct a list of parameter types inside a promoted pattern.
paramPatTys :: List ParamPat -> List Ty
paramPatTys [] = []
paramPatTys (p : ps) = paramPatTy p : paramPatTys ps

patternTy :: Nat -> FamilyPat -> Ty
patternTy n Capture = TVar (remainingVars n Capture)
patternTy _ (Repeat x) = TVar x
patternTy n (Constructor d ps) = tConApp d (patternArgsFrom n ps)
patternTy n (Promoted d i ts ps) = TPro d i (paramPatTys ts) (patternArgsFrom n ps)

-- | Return the upper bound after consuming all captures in one pattern.
remainingVars :: Nat -> FamilyPat -> Nat
remainingVars n Capture = minus n (Succ Zero)
remainingVars n (Repeat _) = n
remainingVars n (Constructor _ ps) = minus n (nextVar Zero ps)
remainingVars n (Promoted _ _ _ ps) = minus n (nextVar Zero ps)

-- | Return the first index beyond the capture vector.
nextVar :: Nat -> List FamilyPat -> Nat
nextVar n [] = n
nextVar n (p : ps) = nextVar (afterPat n p) ps

afterPat :: Nat -> FamilyPat -> Nat
afterPat n Capture = Succ n
afterPat n (Repeat _) = n
afterPat n (Constructor _ ps) = nextVar n ps
afterPat n (Promoted _ _ _ ps) = nextVar n ps

{- | Return only equations that this declaration authorizes.
Ignore a raw rule list in the registered neutral mode. Signature
formation also rejects a nonempty list in this mode.
-}
executableRules :: FamilyMode -> List FamilyRule -> List FamilyRule
executableRules OpenEquations rs = rs
executableRules ClosedEquations rs = rs
executableRules (RegisteredNeutral _) _ = []

-- | Require pairwise rigid mismatch for ordinary open equations.
consistentRules :: FamilyMode -> List FamilyRule -> Bool
consistentRules ClosedEquations _ = True
consistentRules (RegisteredNeutral _) _ = False
consistentRules OpenEquations [] = True
consistentRules OpenEquations (MkFamilyRule _ ps _ : rs) = both (allApart ps rs) (consistentRules OpenEquations rs)

both :: Bool -> Bool -> Bool
both False _ = False
both True b = b

eitherPat :: Bool -> Bool -> Bool
eitherPat True _ = True
eitherPat False b = b

allApart :: List FamilyPat -> List FamilyRule -> Bool
allApart _ [] = True
allApart ps (MkFamilyRule _ qs _ : rest) = both (apartPats ps qs) (allApart ps rest)

apartPats :: List FamilyPat -> List FamilyPat -> Bool
apartPats [] _ = False
apartPats (_ : _) [] = False
apartPats (p : ps) (q : qs) = eitherPat (apartPat p q) (apartPats ps qs)

apartPat :: FamilyPat -> FamilyPat -> Bool
apartPat (Constructor d ps) (Constructor e qs) = apartAt (eqNat d e) ps qs
apartPat (Promoted d i _ ps) (Promoted e j _ qs)
    | eqNat i j = apartAt (eqNat d e) ps qs
    | otherwise = True
apartPat _ _ = False

apartAt :: Bool -> List FamilyPat -> List FamilyPat -> Bool
apartAt False _ _ = True
apartAt True ps qs = apartPats ps qs

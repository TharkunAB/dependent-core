{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Size and type substitution, instantiation, and well-formedness of sized types.
module DHCore.Dep.Sized.NbE.TypeSubstitution (
    SubNatGeSimple (..),
    SubstPayloadUnder1,
    TSubEnv (..),
    WfCtx (..),
    fieldSizeZeroShift,
    instParamVars,
    instSTyTypes (..),
    instSTyTypesNil,
    instSTyTypesShiftType,
    instSTysTypes (..),
    instTypesConAltMu,
    instTypesConAltNu,
    instTypesInstConMu,
    instTypesInstNuField,
    instTypesInstPos,
    lenInstSTysParamsZero,
    lenInstSTysTypes,
    lenShiftSTysSizeRaw,
    muFieldConAltEq,
    muFieldIgnoreS,
    nthShiftSTysSize,
    plusN (..),
    posOneFinInstEq,
    posZeroIgnoreS,
    posZeroNoArgs,
    posZeroShiftSize,
    shasTypeWf,
    shiftSTySizeN (..),
    shiftShiftSTySize,
    shiftShiftSTysSize,
    shiftSizeInstSTyTypes,
    shiftSizeInstSTysTypes,
    shiftTSubEnv,
    subNatEq,
    subNatGe,
    subNatLt,
    subNatPlus,
    substInstSTyTypes,
    substShiftSTySize,
    substShiftSTysSize,
    substSizeInstSTyTypes,
    substSizeSubstTypeSTy,
    wfCtxShiftType,
    wfExtractAllSize,
    wfExtractAllType,
    wfExtractArr,
    wfExtractDelayed,
    wfExtractLeArr,
    wfExtractList,
    wfExtractLtArr,
    wfFixHandleTy,
    wfInstPosSTy,
    wfInstPosSTys,
    wfInstSTyTypes,
    wfInstSTysTypes,
    wfLiftTo1,
    wfMuField,
    wfNthSTy,
    wfShiftSTySize,
    wfShiftSTySizeN,
    wfShiftSTyType,
    wfShiftSTysSize,
    wfSubstSTySize,
    wfSubstSTyType,
) where

import DHCore.Arith (
    Dich (..),
    Tri (..),
    dich,
    leSuccR,
    shiftVarGe,
    shiftVarLt,
    thickEq,
    thickGt,
    thickLt,
    thickShiftVar,
    tri,
 )
import DHCore.Dep.Sig (Is (..), Lookup (..))
import DHCore.Dep.Sized.Algebra (
    ExtSizeExpr (..),
    SizeExpr (..),
    shiftExtSize (..),
    shiftSize (..),
    substExtSize (..),
    substSize (..),
 )
import DHCore.Dep.Sized.Typing (
    SHasType (..),
    STyCtx,
    conAltTy (..),
    fixHandleTy (..),
    sFunTys (..),
 )
import DHCore.Dep.Sized.Variance (
    FieldSizeOk (..),
    MuFieldOk (..),
    MuFieldsOk (..),
    NuFieldOk (..),
    NuFieldsOk (..),
    PosSTy (..),
    PosSTys (..),
    SConSpec (..),
    SDecl (..),
    SDeclKind (..),
    SLevel (..),
    SSig,
    STy (..),
    WfSTy (..),
    WfSTys (..),
    instConFields (..),
    instSTyParams (..),
    instSTysParams (..),
    lenSTys (..),
    nthSTy (..),
    paramVars (..),
    paramVarsFrom (..),
    shiftSTySize (..),
    shiftSTyType (..),
    shiftSTysSize (..),
    shiftSTysType (..),
    substSTySize (..),
    substSTyType (..),
    substSTysSize (..),
    substSTysType (..),
 )
import DHCore.Type (shiftVar (..), thick (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat, leRefl, leTrans, ltLeTrans, notLtZero)
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

-- | Type synonym substituting payload parameters @args@ under one size binder @SVar Zero@.
type SubstPayloadUnder1 args f = instSTyParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) f

-- | Shift-commutation on 'Nat' variables: for @i <= c@.
shiftShiftVar :: LE i c -> foreach (x :: Nat) -> shiftVar (Succ c) (shiftVar i x) :~: shiftVar i (shiftVar c x)
shiftShiftVar LEZero Zero = Refl
shiftShiftVar LEZero (Succ _) = Refl
shiftShiftVar (LESucc _) Zero = Refl
shiftShiftVar (LESucc le) (Succ x) = case shiftShiftVar le x of Refl -> Refl

-- | Shift-commutation on 'SizeExpr': for @i <= c@.
shiftShiftSize :: forall i c. LE i c -> foreach (s :: SizeExpr) -> shiftSize (Succ c) (shiftSize i s) :~: shiftSize i (shiftSize c s)
shiftShiftSize le (SVar x) = case shiftShiftVar le x of Refl -> Refl
shiftShiftSize _ Size0 = Refl
shiftShiftSize le (SizeUp s) = case shiftShiftSize le s of Refl -> Refl
shiftShiftSize le (SizeMax a b) = case shiftShiftSize le a of
    Refl -> case shiftShiftSize le b of Refl -> Refl

-- | Shift-commutation on 'ExtSizeExpr': for @i <= c@.
shiftShiftExtSize :: LE i c -> foreach (s :: ExtSizeExpr) -> shiftExtSize (Succ c) (shiftExtSize i s) :~: shiftExtSize i (shiftExtSize c s)
shiftShiftExtSize le (EFin s) = case shiftShiftSize le s of Refl -> Refl
shiftShiftExtSize _ EInfty = Refl

-- | Shift-commutation on 'STy': for @i <= c@.
shiftShiftSTySize :: LE i c -> foreach (t :: STy) -> shiftSTySize (Succ c) (shiftSTySize i t) :~: shiftSTySize i (shiftSTySize c t)
shiftShiftSTySize _ (STVar _) = Refl
shiftShiftSTySize _ STUnit = Refl
shiftShiftSTySize _ STBool = Refl
shiftShiftSTySize _ STNat = Refl
shiftShiftSTySize le (STProd a b) = case shiftShiftSTySize le a of
    Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STArr a b) = case shiftShiftSTySize le a of
    Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STAllSize b) = case shiftShiftSTySize (LESucc le) b of Refl -> Refl
shiftShiftSTySize le (STLtArr i s b) = case shiftShiftSize le i of
    Refl -> case shiftShiftExtSize le s of
        Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STLeArr s1 s2 b) = case shiftShiftExtSize le s1 of
    Refl -> case shiftShiftExtSize le s2 of
        Refl -> case shiftShiftSTySize le b of Refl -> Refl
shiftShiftSTySize le (STDelayed s b) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTySize (LESucc le) b of Refl -> Refl
shiftShiftSTySize le (STList s a) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTySize le a of Refl -> Refl
shiftShiftSTySize le (STMu _ s as) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTysSize le as of Refl -> Refl
shiftShiftSTySize le (STNu _ s as) = case shiftShiftExtSize le s of
    Refl -> case shiftShiftSTysSize le as of Refl -> Refl
shiftShiftSTySize le (STAllType b) = case shiftShiftSTySize le b of Refl -> Refl

-- | Pointwise 'shiftShiftSTySize'.
shiftShiftSTysSize :: forall i c. LE i c -> foreach (ts :: List STy) -> shiftSTysSize (Succ c) (shiftSTysSize i ts) :~: shiftSTysSize i (shiftSTysSize c ts)
shiftShiftSTysSize _ [] = Refl
shiftShiftSTysSize le (t : ts) = case shiftShiftSTySize le t of
    Refl -> case shiftShiftSTysSize le ts of Refl -> Refl

-- | Shift-subst commutation on 'SizeExpr': for @i <= c@.
shiftSubstSize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (s :: SizeExpr) ->
    substSize (Succ c) (shiftSize i r) (shiftSize i s) :~: shiftSize i (substSize c r s)
shiftSubstSize i c le r (SVar x) = case tri x c of
    TriLt lt -> case thickLt c x lt of
        Refl -> case dich i x of
            DichLe leIX -> case shiftVarGe i x leIX of
                Refl -> case thickLt (Succ c) (Succ x) (LESucc lt) of Refl -> Refl
            DichGt gtIX -> case shiftVarLt i x gtIX of
                Refl -> case thickLt (Succ c) x (leSuccR lt) of Refl -> Refl
    TriEq Refl -> case thickEq c of
        Refl -> case shiftVarGe i c le of
            Refl -> case thickEq (Succ c) of Refl -> Refl
    TriGt k Refl leCK -> case thickGt c k leCK of
        Refl -> case shiftVarGe i (Succ k) (leSuccR (leTrans le leCK)) of
            Refl -> case thickGt (Succ c) (Succ k) (LESucc leCK) of
                Refl -> case shiftVarGe i k (leTrans le leCK) of Refl -> Refl
shiftSubstSize _ _ _ _ Size0 = Refl
shiftSubstSize i c le r (SizeUp s) = case shiftSubstSize i c le r s of Refl -> Refl
shiftSubstSize i c le r (SizeMax a b) = case shiftSubstSize i c le r a of
    Refl -> case shiftSubstSize i c le r b of Refl -> Refl

-- | Shift-subst commutation on 'ExtSizeExpr': for @i <= c@.
shiftSubstExtSize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (s :: ExtSizeExpr) ->
    substExtSize (Succ c) (shiftSize i r) (shiftExtSize i s) :~: shiftExtSize i (substExtSize c r s)
shiftSubstExtSize i c le r (EFin s) = case shiftSubstSize i c le r s of Refl -> Refl
shiftSubstExtSize _ _ _ _ EInfty = Refl

-- | Shift-subst commutation on 'STy': for @i <= c@.
shiftSubstSTySize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (t :: STy) ->
    substSTySize (Succ c) (shiftSize i r) (shiftSTySize i t) :~: shiftSTySize i (substSTySize c r t)
shiftSubstSTySize _ _ _ _ (STVar _) = Refl
shiftSubstSTySize _ _ _ _ STUnit = Refl
shiftSubstSTySize _ _ _ _ STBool = Refl
shiftSubstSTySize _ _ _ _ STNat = Refl
shiftSubstSTySize i c le r (STProd a b) = case shiftSubstSTySize i c le r a of
    Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STArr a b) = case shiftSubstSTySize i c le r a of
    Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STAllSize b) =
    case shiftShiftSize @Zero @i LEZero r of
        Refl -> case shiftSubstSTySize (Succ i) (Succ c) (LESucc le) (shiftSize Zero r) b of Refl -> Refl
shiftSubstSTySize i c le r (STLtArr a s b) = case shiftSubstSize i c le r a of
    Refl -> case shiftSubstExtSize i c le r s of
        Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STLeArr s1 s2 b) = case shiftSubstExtSize i c le r s1 of
    Refl -> case shiftSubstExtSize i c le r s2 of
        Refl -> case shiftSubstSTySize i c le r b of Refl -> Refl
shiftSubstSTySize i c le r (STDelayed s b) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftShiftSize @Zero @i LEZero r of
        Refl -> case shiftSubstSTySize (Succ i) (Succ c) (LESucc le) (shiftSize Zero r) b of Refl -> Refl
shiftSubstSTySize i c le r (STList s a) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftSubstSTySize i c le r a of Refl -> Refl
shiftSubstSTySize i c le r (STMu _ s as) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftSubstSTysSize i c le r as of Refl -> Refl
shiftSubstSTySize i c le r (STNu _ s as) = case shiftSubstExtSize i c le r s of
    Refl -> case shiftSubstSTysSize i c le r as of Refl -> Refl
shiftSubstSTySize i c le r (STAllType b) = case shiftSubstSTySize i c le r b of Refl -> Refl

-- | Pointwise 'shiftSubstSTySize'.
shiftSubstSTysSize ::
    foreach (i :: Nat) (c :: Nat) ->
    LE i c ->
    foreach (r :: SizeExpr) (ts :: List STy) ->
    substSTysSize (Succ c) (shiftSize i r) (shiftSTysSize i ts) :~: shiftSTysSize i (substSTysSize c r ts)
shiftSubstSTysSize _ _ _ _ [] = Refl
shiftSubstSTysSize i c le r (t : ts) = case shiftSubstSTySize i c le r t of
    Refl -> case shiftSubstSTysSize i c le r ts of Refl -> Refl

-- | Subst-shift cancellation on 'SizeExpr'.
substShiftSize :: foreach (c :: Nat) (r :: SizeExpr) (s :: SizeExpr) -> substSize c r (shiftSize c s) :~: s
substShiftSize c _ (SVar x) = case thickShiftVar c x of Refl -> Refl
substShiftSize _ _ Size0 = Refl
substShiftSize c r (SizeUp s) = case substShiftSize c r s of Refl -> Refl
substShiftSize c r (SizeMax a b) = case substShiftSize c r a of
    Refl -> case substShiftSize c r b of Refl -> Refl

-- | Subst-shift cancellation on 'ExtSizeExpr'.
substShiftExtSize :: foreach (c :: Nat) (r :: SizeExpr) (s :: ExtSizeExpr) -> substExtSize c r (shiftExtSize c s) :~: s
substShiftExtSize c r (EFin s) = case substShiftSize c r s of Refl -> Refl
substShiftExtSize _ _ EInfty = Refl

-- | Subst-shift cancellation on 'STy'.
substShiftSTySize :: foreach (c :: Nat) (r :: SizeExpr) (t :: STy) -> substSTySize c r (shiftSTySize c t) :~: t
substShiftSTySize _ _ (STVar _) = Refl
substShiftSTySize _ _ STUnit = Refl
substShiftSTySize _ _ STBool = Refl
substShiftSTySize _ _ STNat = Refl
substShiftSTySize c r (STProd a b) = case substShiftSTySize c r a of
    Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STArr a b) = case substShiftSTySize c r a of
    Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STAllSize b) = case substShiftSTySize (Succ c) (shiftSize Zero r) b of Refl -> Refl
substShiftSTySize c r (STLtArr i s b) = case substShiftSize c r i of
    Refl -> case substShiftExtSize c r s of
        Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STLeArr s1 s2 b) = case substShiftExtSize c r s1 of
    Refl -> case substShiftExtSize c r s2 of
        Refl -> case substShiftSTySize c r b of Refl -> Refl
substShiftSTySize c r (STDelayed s b) = case substShiftExtSize c r s of
    Refl -> case substShiftSTySize (Succ c) (shiftSize Zero r) b of Refl -> Refl
substShiftSTySize c r (STList s a) = case substShiftExtSize c r s of
    Refl -> case substShiftSTySize c r a of Refl -> Refl
substShiftSTySize c r (STMu _ s as) = case substShiftExtSize c r s of
    Refl -> case substShiftSTysSize c r as of Refl -> Refl
substShiftSTySize c r (STNu _ s as) = case substShiftExtSize c r s of
    Refl -> case substShiftSTysSize c r as of Refl -> Refl
substShiftSTySize c r (STAllType b) = case substShiftSTySize c r b of Refl -> Refl

-- | Pointwise 'substShiftSTySize'.
substShiftSTysSize :: foreach (c :: Nat) (r :: SizeExpr) (ts :: List STy) -> substSTysSize c r (shiftSTysSize c ts) :~: ts
substShiftSTysSize _ _ [] = Refl
substShiftSTysSize c r (t : ts) = case substShiftSTySize c r t of
    Refl -> case substShiftSTysSize c r ts of Refl -> Refl

-- | Closed 'FieldSizeOk Zero' is invariant under shifting and substituting sizes.
fieldSizeZeroShift :: foreach (c :: Nat) -> FieldSizeOk Zero s -> shiftExtSize c s :~: s
fieldSizeZeroShift _ FSZero = Refl
fieldSizeZeroShift _ FSInfty = Refl
fieldSizeZeroShift _ (FSVar lt) = case notLtZero lt of {}

fieldSizeZeroSubst :: foreach (c :: Nat) (r :: SizeExpr) -> FieldSizeOk Zero s -> substExtSize c r s :~: s
fieldSizeZeroSubst _ _ FSZero = Refl
fieldSizeZeroSubst _ _ FSInfty = Refl
fieldSizeZeroSubst _ _ (FSVar lt) = case notLtZero lt of {}

-- | A closed 'PosSTy sig d Zero Zero' is untouched by 'instSTyParams'.
posZeroNoArgs ::
    foreach (k :: Nat) (as :: List STy) (s :: ExtSizeExpr) ->
    PosSTy sig d Zero Zero f ->
    instSTyParams k as s f :~: f
posZeroNoArgs _ _ _ (PSTVar lt) = case notLtZero lt of {}
posZeroNoArgs _ _ _ PSTUnit = Refl
posZeroNoArgs _ _ _ PSTBool = Refl
posZeroNoArgs _ _ _ PSTNat = Refl
posZeroNoArgs k as s (PSTProd a b) = case posZeroNoArgs k as s a of
    Refl -> case posZeroNoArgs k as s b of Refl -> Refl
posZeroNoArgs k as s (PSTArr a b) = case posZeroNoArgs k as s a of
    Refl -> case posZeroNoArgs k as s b of Refl -> Refl
posZeroNoArgs k as s (PSTList FSZero a) = case posZeroNoArgs k as s a of Refl -> Refl
posZeroNoArgs k as s (PSTList FSInfty a) = case posZeroNoArgs k as s a of Refl -> Refl
posZeroNoArgs _ _ _ (PSTList (FSVar lt) _) = case notLtZero lt of {}
posZeroNoArgs k as s (PSTMu _ _ FSZero _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs k as s (PSTMu _ _ FSInfty _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs _ _ _ (PSTMu _ _ (FSVar lt) _ _) = case notLtZero lt of {}
posZeroNoArgs k as s (PSTNu _ _ FSZero _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs k as s (PSTNu _ _ FSInfty _ xs) = case posZeroNoArgsList k as s xs of Refl -> Refl
posZeroNoArgs _ _ _ (PSTNu _ _ (FSVar lt) _ _) = case notLtZero lt of {}

-- | Pointwise 'posZeroNoArgs'.
posZeroNoArgsList ::
    foreach (k :: Nat) (as :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d Zero Zero fs ->
    instSTysParams k as s fs :~: fs
posZeroNoArgsList _ _ _ PSTsNil = Refl
posZeroNoArgsList k as s (PSTsCons f fs) = case posZeroNoArgs k as s f of
    Refl -> case posZeroNoArgsList k as s fs of Refl -> Refl

-- | A closed 'PosSTy sig d Zero Zero' is invariant under 'shiftSTySize c'.
posZeroShiftSize :: foreach (c :: Nat) -> PosSTy sig d Zero Zero f -> shiftSTySize c f :~: f
posZeroShiftSize _ (PSTVar lt) = case notLtZero lt of {}
posZeroShiftSize _ PSTUnit = Refl
posZeroShiftSize _ PSTBool = Refl
posZeroShiftSize _ PSTNat = Refl
posZeroShiftSize c (PSTProd a b) = case posZeroShiftSize c a of
    Refl -> case posZeroShiftSize c b of Refl -> Refl
posZeroShiftSize c (PSTArr a b) = case posZeroShiftSize c a of
    Refl -> case posZeroShiftSize c b of Refl -> Refl
posZeroShiftSize c (PSTList fs a) = case fieldSizeZeroShift c fs of
    Refl -> case posZeroShiftSize c a of Refl -> Refl
posZeroShiftSize c (PSTMu _ _ fs _ xs) = case fieldSizeZeroShift c fs of
    Refl -> case posZeroShiftSizeList c xs of Refl -> Refl
posZeroShiftSize c (PSTNu _ _ fs _ xs) = case fieldSizeZeroShift c fs of
    Refl -> case posZeroShiftSizeList c xs of Refl -> Refl

-- | Pointwise 'posZeroShiftSize'.
posZeroShiftSizeList :: foreach (c :: Nat) -> PosSTys sig d Zero Zero fs -> shiftSTysSize c fs :~: fs
posZeroShiftSizeList _ PSTsNil = Refl
posZeroShiftSizeList c (PSTsCons f fs) = case posZeroShiftSize c f of
    Refl -> case posZeroShiftSizeList c fs of Refl -> Refl

-- | A closed 'PosSTy sig d Zero Zero' is invariant under 'substSTySize c r'.
posZeroSubstSize :: foreach (c :: Nat) (r :: SizeExpr) -> PosSTy sig d Zero Zero f -> substSTySize c r f :~: f
posZeroSubstSize _ _ (PSTVar lt) = case notLtZero lt of {}
posZeroSubstSize _ _ PSTUnit = Refl
posZeroSubstSize _ _ PSTBool = Refl
posZeroSubstSize _ _ PSTNat = Refl
posZeroSubstSize c r (PSTProd a b) = case posZeroSubstSize c r a of
    Refl -> case posZeroSubstSize c r b of Refl -> Refl
posZeroSubstSize c r (PSTArr a b) = case posZeroSubstSize c r a of
    Refl -> case posZeroSubstSize c r b of Refl -> Refl
posZeroSubstSize c r (PSTList fs a) = case fieldSizeZeroSubst c r fs of
    Refl -> case posZeroSubstSize c r a of Refl -> Refl
posZeroSubstSize c r (PSTMu _ _ fs _ xs) = case fieldSizeZeroSubst c r fs of
    Refl -> case posZeroSubstSizeList c r xs of Refl -> Refl
posZeroSubstSize c r (PSTNu _ _ fs _ xs) = case fieldSizeZeroSubst c r fs of
    Refl -> case posZeroSubstSizeList c r xs of Refl -> Refl

-- | Pointwise 'posZeroSubstSize'.
posZeroSubstSizeList :: foreach (c :: Nat) (r :: SizeExpr) -> PosSTys sig d Zero Zero fs -> substSTysSize c r fs :~: fs
posZeroSubstSizeList _ _ PSTsNil = Refl
posZeroSubstSizeList c r (PSTsCons f fs) = case posZeroSubstSize c r f of
    Refl -> case posZeroSubstSizeList c r fs of Refl -> Refl

-- | Repeated zero-cutoff size shifting on 'STy'.
shiftSTySizeN :: Nat -> STy -> STy
shiftSTySizeN Zero t = t
shiftSTySizeN (Succ k) t = shiftSTySize Zero (shiftSTySizeN k t)

-- | Local Peano addition on 'Nat'.
plusN :: Nat -> Nat -> Nat
plusN Zero n = n
plusN (Succ m) n = Succ (plusN m n)

-- | Length preservation of 'shiftSTysSize'.
lenShiftSTysSizeRaw :: foreach (c :: Nat) (xs :: List STy) -> lenSTys (shiftSTysSize c xs) :~: lenSTys xs
lenShiftSTysSizeRaw _ [] = Refl
lenShiftSTysSizeRaw c (_ : xs) = case lenShiftSTysSizeRaw c xs of Refl -> Refl

-- | Length preservation of 'instSTysParams' on 'PosSTys'.
lenInstSTysParamsZero ::
    foreach (k :: Nat) (as :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d sd arity ts ->
    lenSTys (instSTysParams k as s ts) :~: lenSTys ts
lenInstSTysParamsZero _ _ _ PSTsNil = Refl
lenInstSTysParamsZero k as s (PSTsCons _ ts) = case lenInstSTysParamsZero k as s ts of Refl -> Refl

-- | Size substitution commutes with type-variable shifting.
substSizeShiftTypeSTy ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (t :: STy) ->
    substSTySize c r (shiftSTyType k t) :~: shiftSTyType k (substSTySize c r t)
substSizeShiftTypeSTy _ _ _ (STVar _) = Refl
substSizeShiftTypeSTy _ _ _ STUnit = Refl
substSizeShiftTypeSTy _ _ _ STBool = Refl
substSizeShiftTypeSTy _ _ _ STNat = Refl
substSizeShiftTypeSTy c r k (STProd a b) = case substSizeShiftTypeSTy c r k a of
    Refl -> case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STArr a b) = case substSizeShiftTypeSTy c r k a of
    Refl -> case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STAllSize b) = case substSizeShiftTypeSTy (Succ c) (shiftSize Zero r) k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STLtArr _ _ b) = case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STLeArr _ _ b) = case substSizeShiftTypeSTy c r k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STDelayed _ b) = case substSizeShiftTypeSTy (Succ c) (shiftSize Zero r) k b of Refl -> Refl
substSizeShiftTypeSTy c r k (STList _ a) = case substSizeShiftTypeSTy c r k a of Refl -> Refl
substSizeShiftTypeSTy c r k (STMu _ _ as) = case substSizeShiftTypeSTys c r k as of Refl -> Refl
substSizeShiftTypeSTy c r k (STNu _ _ as) = case substSizeShiftTypeSTys c r k as of Refl -> Refl
substSizeShiftTypeSTy c r k (STAllType b) = case substSizeShiftTypeSTy c r (Succ k) b of Refl -> Refl

-- | Pointwise 'substSizeShiftTypeSTy'.
substSizeShiftTypeSTys ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (ts :: List STy) ->
    substSTysSize c r (shiftSTysType k ts) :~: shiftSTysType k (substSTysSize c r ts)
substSizeShiftTypeSTys _ _ _ [] = Refl
substSizeShiftTypeSTys c r k (t : ts) = case substSizeShiftTypeSTy c r k t of
    Refl -> case substSizeShiftTypeSTys c r k ts of Refl -> Refl

-- | Size substitution commutes with type substitution.
substSizeSubstTypeSTy ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (u :: STy) (t :: STy) ->
    substSTySize c r (substSTyType k u t) :~: substSTyType k (substSTySize c r u) (substSTySize c r t)
substSizeSubstTypeSTy c r k u (STVar x) = case thick k x of
    Nothing -> Refl
    Just _ -> Refl
substSizeSubstTypeSTy _ _ _ _ STUnit = Refl
substSizeSubstTypeSTy _ _ _ _ STBool = Refl
substSizeSubstTypeSTy _ _ _ _ STNat = Refl
substSizeSubstTypeSTy c r k u (STProd a b) = case substSizeSubstTypeSTy c r k u a of
    Refl -> case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STArr a b) = case substSizeSubstTypeSTy c r k u a of
    Refl -> case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STAllSize b) =
    case substSizeSubstTypeSTy (Succ c) (shiftSize Zero r) k (shiftSTySize Zero u) b of
        Refl -> case shiftSubstSTySize Zero c LEZero r u of Refl -> Refl
substSizeSubstTypeSTy c r k u (STLtArr _ _ b) = case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STLeArr _ _ b) = case substSizeSubstTypeSTy c r k u b of Refl -> Refl
substSizeSubstTypeSTy c r k u (STDelayed _ b) =
    case substSizeSubstTypeSTy (Succ c) (shiftSize Zero r) k (shiftSTySize Zero u) b of
        Refl -> case shiftSubstSTySize Zero c LEZero r u of Refl -> Refl
substSizeSubstTypeSTy c r k u (STList _ a) = case substSizeSubstTypeSTy c r k u a of Refl -> Refl
substSizeSubstTypeSTy c r k u (STMu _ _ as) = case substSizeSubstTypeSTys c r k u as of Refl -> Refl
substSizeSubstTypeSTy c r k u (STNu _ _ as) = case substSizeSubstTypeSTys c r k u as of Refl -> Refl
substSizeSubstTypeSTy c r k u (STAllType b) =
    case substSizeSubstTypeSTy c r (Succ k) (shiftSTyType Zero u) b of
        Refl -> case substSizeShiftTypeSTy c r Zero u of Refl -> Refl

-- | Pointwise 'substSizeSubstTypeSTy'.
substSizeSubstTypeSTys ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (u :: STy) (ts :: List STy) ->
    substSTysSize c r (substSTysType k u ts) :~: substSTysType k (substSTySize c r u) (substSTysSize c r ts)
substSizeSubstTypeSTys _ _ _ _ [] = Refl
substSizeSubstTypeSTys c r k u (t : ts) = case substSizeSubstTypeSTy c r k u t of
    Refl -> case substSizeSubstTypeSTys c r k u ts of Refl -> Refl

-- | Size shifting preserves 'WfSTy'.
wfShiftSTySize :: foreach (c :: Nat) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount lvl (shiftSTySize c t)
wfShiftSTySize _ (WfSTVar lt) = WfSTVar lt
wfShiftSTySize _ WfSTUnit = WfSTUnit
wfShiftSTySize _ WfSTBool = WfSTBool
wfShiftSTySize _ WfSTNat = WfSTNat
wfShiftSTySize c (WfSTProd a b) = WfSTProd (wfShiftSTySize c a) (wfShiftSTySize c b)
wfShiftSTySize c (WfSTArr a b) = WfSTArr (wfShiftSTySize c a) (wfShiftSTySize c b)
wfShiftSTySize c (WfSTAllSize b) = WfSTAllSize (wfShiftSTySize (Succ c) b)
wfShiftSTySize c (WfSTLtArr b) = WfSTLtArr (wfShiftSTySize c b)
wfShiftSTySize c (WfSTLeArr b) = WfSTLeArr (wfShiftSTySize c b)
wfShiftSTySize c (WfSTDelayed b) = WfSTDelayed (wfShiftSTySize (Succ c) b)
wfShiftSTySize c (WfSTList a) = WfSTList (wfShiftSTySize c a)
wfShiftSTySize c (WfSTMu ld eqLen as) =
    WfSTMu ld (case lenShiftSTysSizeWf c as of Refl -> eqLen) (wfShiftSTysSize c as)
wfShiftSTySize c (WfSTNu ld eqLen as) =
    WfSTNu ld (case lenShiftSTysSizeWf c as of Refl -> eqLen) (wfShiftSTysSize c as)
wfShiftSTySize c (WfSTAllType b) = WfSTAllType (wfShiftSTySize c b)
wfShiftSTySize c (WfST0To1 a) = WfST0To1 (wfShiftSTySize c a)

-- | Length preservation of 'shiftSTysSize' indexed by 'WfSTys'.
lenShiftSTysSizeWf :: foreach (c :: Nat) -> WfSTys sig tvCount ts -> lenSTys (shiftSTysSize c ts) :~: lenSTys ts
lenShiftSTysSizeWf _ WfSTysNil = Refl
lenShiftSTysSizeWf c (WfSTysCons _ rest) = case lenShiftSTysSizeWf c rest of Refl -> Refl

-- | Pointwise 'wfShiftSTySize'.
wfShiftSTysSize :: foreach (c :: Nat) -> WfSTys sig tvCount ts -> WfSTys sig tvCount (shiftSTysSize c ts)
wfShiftSTysSize _ WfSTysNil = WfSTysNil
wfShiftSTysSize c (WfSTysCons t ts) = WfSTysCons (wfShiftSTySize c t) (wfShiftSTysSize c ts)

-- | Repeated zero-cutoff size shifting preserves 'WfSTy'.
wfShiftSTySizeN :: foreach (k :: Nat) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount lvl (shiftSTySizeN k t)
wfShiftSTySizeN Zero w = w
wfShiftSTySizeN (Succ k) w = wfShiftSTySize Zero (wfShiftSTySizeN k w)

-- | Length preservation of 'substSTysSize' indexed by 'WfSTys'.
lenSubstSTysSizeWf :: foreach (c :: Nat) (r :: SizeExpr) -> WfSTys sig tvCount ts -> lenSTys (substSTysSize c r ts) :~: lenSTys ts
lenSubstSTysSizeWf _ _ WfSTysNil = Refl
lenSubstSTysSizeWf c r (WfSTysCons _ rest) = case lenSubstSTysSizeWf c r rest of Refl -> Refl

-- | Size substitution preserves 'WfSTy'.
wfSubstSTySize :: foreach (c :: Nat) (r :: SizeExpr) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount lvl (substSTySize c r t)
wfSubstSTySize _ _ (WfSTVar lt) = WfSTVar lt
wfSubstSTySize _ _ WfSTUnit = WfSTUnit
wfSubstSTySize _ _ WfSTBool = WfSTBool
wfSubstSTySize _ _ WfSTNat = WfSTNat
wfSubstSTySize c r (WfSTProd a b) = WfSTProd (wfSubstSTySize c r a) (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTArr a b) = WfSTArr (wfSubstSTySize c r a) (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTAllSize b) = WfSTAllSize (wfSubstSTySize (Succ c) (shiftSize Zero r) b)
wfSubstSTySize c r (WfSTLtArr b) = WfSTLtArr (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTLeArr b) = WfSTLeArr (wfSubstSTySize c r b)
wfSubstSTySize c r (WfSTDelayed b) = WfSTDelayed (wfSubstSTySize (Succ c) (shiftSize Zero r) b)
wfSubstSTySize c r (WfSTList a) = WfSTList (wfSubstSTySize c r a)
wfSubstSTySize c r (WfSTMu ld eqLen as) =
    WfSTMu ld (case lenSubstSTysSizeWf c r as of Refl -> eqLen) (wfSubstSTysSize c r as)
wfSubstSTySize c r (WfSTNu ld eqLen as) =
    WfSTNu ld (case lenSubstSTysSizeWf c r as of Refl -> eqLen) (wfSubstSTysSize c r as)
wfSubstSTySize c r (WfSTAllType b) = WfSTAllType (wfSubstSTySize c r b)
wfSubstSTySize c r (WfST0To1 a) = WfST0To1 (wfSubstSTySize c r a)

-- | Pointwise 'wfSubstSTySize'.
wfSubstSTysSize :: foreach (c :: Nat) (r :: SizeExpr) -> WfSTys sig tvCount ts -> WfSTys sig tvCount (substSTysSize c r ts)
wfSubstSTysSize _ _ WfSTysNil = WfSTysNil
wfSubstSTysSize c r (WfSTysCons t ts) = WfSTysCons (wfSubstSTySize c r t) (wfSubstSTysSize c r ts)

-- | Shifting a bounded variable preserves @LTNat x n -> LTNat (shiftVar c x) (Succ n)@.
shiftVarLtSucc :: foreach (c :: Nat) (x :: Nat) (n :: Nat) -> LTNat x n -> LTNat (shiftVar c x) (Succ n)
shiftVarLtSucc c x _ lt = case dich c x of
    DichGt ltXC -> case shiftVarLt c x ltXC of Refl -> leSuccR lt
    DichLe leCX -> case shiftVarGe c x leCX of Refl -> LESucc lt

-- | Length preservation of 'shiftSTysType' indexed by 'WfSTys'.
lenShiftSTysTypeWf :: foreach (c :: Nat) -> WfSTys sig tvCount ts -> lenSTys (shiftSTysType c ts) :~: lenSTys ts
lenShiftSTysTypeWf _ WfSTysNil = Refl
lenShiftSTysTypeWf c (WfSTysCons _ rest) = case lenShiftSTysTypeWf c rest of Refl -> Refl

-- | Type-variable shifting preserves 'WfSTy' while incrementing @tvCount@.
wfShiftSTyType ::
    foreach (c :: Nat) (tvCount :: Nat) (t :: STy) ->
    WfSTy sig tvCount lvl t ->
    WfSTy sig (Succ tvCount) lvl (shiftSTyType c t)
wfShiftSTyType c tvCount (STVar x) (WfSTVar lt) = WfSTVar (shiftVarLtSucc c x tvCount lt)
wfShiftSTyType _ _ STUnit WfSTUnit = WfSTUnit
wfShiftSTyType _ _ STBool WfSTBool = WfSTBool
wfShiftSTyType _ _ STNat WfSTNat = WfSTNat
wfShiftSTyType c tvCount (STProd a b) (WfSTProd wa wb) =
    WfSTProd (wfShiftSTyType c tvCount a wa) (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STArr a b) (WfSTArr wa wb) =
    WfSTArr (wfShiftSTyType c tvCount a wa) (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STAllSize b) (WfSTAllSize wb) =
    WfSTAllSize (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STLtArr _ _ b) (WfSTLtArr wb) =
    WfSTLtArr (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STLeArr _ _ b) (WfSTLeArr wb) =
    WfSTLeArr (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STDelayed _ b) (WfSTDelayed wb) =
    WfSTDelayed (wfShiftSTyType c tvCount b wb)
wfShiftSTyType c tvCount (STList _ a) (WfSTList wa) =
    WfSTList (wfShiftSTyType c tvCount a wa)
wfShiftSTyType c tvCount (STMu _ _ as) (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenShiftSTysTypeWf c was of Refl -> eqLen) (wfShiftSTysType c tvCount as was)
wfShiftSTyType c tvCount (STNu _ _ as) (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenShiftSTysTypeWf c was of Refl -> eqLen) (wfShiftSTysType c tvCount as was)
wfShiftSTyType c tvCount (STAllType b) (WfSTAllType wb) =
    WfSTAllType (wfShiftSTyType (Succ c) (Succ tvCount) b wb)
wfShiftSTyType c tvCount t (WfST0To1 w) = WfST0To1 (wfShiftSTyType c tvCount t w)

-- | Pointwise 'wfShiftSTyType'.
wfShiftSTysType ::
    foreach (c :: Nat) (tvCount :: Nat) (ts :: List STy) ->
    WfSTys sig tvCount ts ->
    WfSTys sig (Succ tvCount) (shiftSTysType c ts)
wfShiftSTysType _ _ [] WfSTysNil = WfSTysNil
wfShiftSTysType c tvCount (t : ts) (WfSTysCons wt wts) =
    WfSTysCons (wfShiftSTyType c tvCount t wt) (wfShiftSTysType c tvCount ts wts)

-- | Length preservation of 'substSTysType' indexed by 'WfSTys'.
lenSubstSTysTypeWf :: foreach (c :: Nat) (u :: STy) -> WfSTys sig tvCount ts -> lenSTys (substSTysType c u ts) :~: lenSTys ts
lenSubstSTysTypeWf _ _ WfSTysNil = Refl
lenSubstSTysTypeWf c u (WfSTysCons _ rest) = case lenSubstSTysTypeWf c u rest of Refl -> Refl

-- | Substituting a small type preserves 'WfSTy' while decrementing @tvCount@.
wfSubstSTyType ::
    foreach (c :: Nat) (tvCount :: Nat) (u :: STy) (t :: STy) ->
    LE c tvCount ->
    WfSTy sig tvCount SL0 u ->
    WfSTy sig (Succ tvCount) lvl t ->
    WfSTy sig tvCount lvl (substSTyType c u t)
wfSubstSTyType c tvCount u (STVar x) leC wfu (WfSTVar lt) = case tri x c of
    TriLt ltXC -> case thickLt c x ltXC of
        Refl -> WfSTVar (ltLeTrans ltXC leC)
    TriEq Refl -> case thickEq c of
        Refl -> wfu
    TriGt k Refl leCK -> case thickGt c k leCK of
        Refl -> case lt of LESucc lt' -> WfSTVar lt'
wfSubstSTyType _ _ _ STUnit _ _ WfSTUnit = WfSTUnit
wfSubstSTyType _ _ _ STBool _ _ WfSTBool = WfSTBool
wfSubstSTyType _ _ _ STNat _ _ WfSTNat = WfSTNat
wfSubstSTyType c tvCount u (STProd a b) leC wfu (WfSTProd wa wb) =
    WfSTProd (wfSubstSTyType c tvCount u a leC wfu wa) (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STArr a b) leC wfu (WfSTArr wa wb) =
    WfSTArr (wfSubstSTyType c tvCount u a leC wfu wa) (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STAllSize b) leC wfu (WfSTAllSize wb) =
    WfSTAllSize (wfSubstSTyType c tvCount (shiftSTySize Zero u) b leC (wfShiftSTySize Zero wfu) wb)
wfSubstSTyType c tvCount u (STLtArr _ _ b) leC wfu (WfSTLtArr wb) =
    WfSTLtArr (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STLeArr _ _ b) leC wfu (WfSTLeArr wb) =
    WfSTLeArr (wfSubstSTyType c tvCount u b leC wfu wb)
wfSubstSTyType c tvCount u (STDelayed _ b) leC wfu (WfSTDelayed wb) =
    WfSTDelayed (wfSubstSTyType c tvCount (shiftSTySize Zero u) b leC (wfShiftSTySize Zero wfu) wb)
wfSubstSTyType c tvCount u (STList _ a) leC wfu (WfSTList wa) =
    WfSTList (wfSubstSTyType c tvCount u a leC wfu wa)
wfSubstSTyType c tvCount u (STMu _ _ as) leC wfu (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenSubstSTysTypeWf c u was of Refl -> eqLen) (wfSubstSTysType c tvCount u as leC wfu was)
wfSubstSTyType c tvCount u (STNu _ _ as) leC wfu (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenSubstSTysTypeWf c u was of Refl -> eqLen) (wfSubstSTysType c tvCount u as leC wfu was)
wfSubstSTyType c tvCount u (STAllType b) leC wfu (WfSTAllType wb) =
    WfSTAllType (wfSubstSTyType (Succ c) (Succ tvCount) (shiftSTyType Zero u) b (LESucc leC) (wfShiftSTyType Zero tvCount u wfu) wb)
wfSubstSTyType c tvCount u t leC wfu (WfST0To1 w) =
    WfST0To1 (wfSubstSTyType c tvCount u t leC wfu w)

-- | Pointwise 'wfSubstSTyType'.
wfSubstSTysType ::
    foreach (c :: Nat) (tvCount :: Nat) (u :: STy) (ts :: List STy) ->
    LE c tvCount ->
    WfSTy sig tvCount SL0 u ->
    WfSTys sig (Succ tvCount) ts ->
    WfSTys sig tvCount (substSTysType c u ts)
wfSubstSTysType _ _ _ [] _ _ WfSTysNil = WfSTysNil
wfSubstSTysType c tvCount u (t : ts) leC wfu (WfSTysCons wt wts) =
    WfSTysCons (wfSubstSTyType c tvCount u t leC wfu wt) (wfSubstSTysType c tvCount u ts leC wfu wts)

-- | Lift any 'WfSTy' to 'SL1'.
wfLiftTo1 :: foreach (lvl :: SLevel) -> WfSTy sig tvCount lvl t -> WfSTy sig tvCount SL1 t
wfLiftTo1 SL0 w = WfST0To1 w
wfLiftTo1 SL1 w = w

-- | Well-formedness of 'fixHandleTy' for an 'SL0' recursion body.
wfFixHandleTy :: WfSTy sig tvCount SL0 bodyTy -> WfSTy sig tvCount SL0 (fixHandleTy bodyTy)
wfFixHandleTy wfBody = WfSTAllSize (WfSTLtArr (wfShiftSTySize (Succ Zero) wfBody))

-- | Look up a well-formed payload argument from 'WfSTys'.
wfNthSTy ::
    LTNat x arity ->
    lenSTys args :~: arity ->
    WfSTys sig tvCount args ->
    WfSTy sig tvCount SL0 (nthSTy args x)
wfNthSTy (LESucc LEZero) Refl (WfSTysCons w _) = w
wfNthSTy (LESucc (LESucc lt)) Refl (WfSTysCons _ rest) = wfNthSTy (LESucc lt) Refl rest

-- | Instantiate a 'PosSTy' into a well-formed 'SL0' type.
wfInstPosSTy ::
    foreach (k :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    WfSTys sig tvCount args ->
    PosSTy sig bound sd arity f ->
    WfSTy sig tvCount SL0 (instSTyParams k args s f)
wfInstPosSTy _ _ _ eqLen was (PSTVar lt) = wfNthSTy lt eqLen was
wfInstPosSTy _ _ _ _ _ PSTUnit = WfSTUnit
wfInstPosSTy _ _ _ _ _ PSTBool = WfSTBool
wfInstPosSTy _ _ _ _ _ PSTNat = WfSTNat
wfInstPosSTy k args s eqLen was (PSTProd a b) =
    WfSTProd (wfInstPosSTy k args s eqLen was a) (wfInstPosSTy k args s eqLen was b)
wfInstPosSTy k args s eqLen was (PSTArr a b) =
    case posZeroNoArgs k args s a of
        Refl -> case posZeroNoArgs Zero [] (EFin Size0) a of
            Refl -> WfSTArr (wfInstPosSTy Zero [] (EFin Size0) Refl WfSTysNil a) (wfInstPosSTy k args s eqLen was b)
wfInstPosSTy k args s eqLen was (PSTList _ a) =
    WfSTList (wfInstPosSTy k args s eqLen was a)
wfInstPosSTy k args s eqLen was (PSTMu _ ld _ eqL xs) =
    WfSTMu ld (case lenInstSTysParamsZero k args s xs of Refl -> eqL) (wfInstPosSTys k args s eqLen was xs)
wfInstPosSTy k args s eqLen was (PSTNu _ ld _ eqL xs) =
    WfSTNu ld (case lenInstSTysParamsZero k args s xs of Refl -> eqL) (wfInstPosSTys k args s eqLen was xs)

-- | Pointwise 'wfInstPosSTy'.
wfInstPosSTys ::
    foreach (k :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    WfSTys sig tvCount args ->
    PosSTys sig bound sd arity fs ->
    WfSTys sig tvCount (instSTysParams k args s fs)
wfInstPosSTys _ _ _ _ _ PSTsNil = WfSTysNil
wfInstPosSTys k args s eqLen was (PSTsCons f fs) =
    WfSTysCons (wfInstPosSTy k args s eqLen was f) (wfInstPosSTys k args s eqLen was fs)

-- | Extract 'WfSTy' components of 'STProd'.
wfExtractProd :: WfSTy sig tvCount SL0 (STProd a b) -> Tuple2 (WfSTy sig tvCount SL0 a) (WfSTy sig tvCount SL0 b)
wfExtractProd (WfSTProd wa wb) = (wa, wb)

-- | Extract 'WfSTy' components of 'STArr'.
wfExtractArr :: WfSTy sig tvCount lvl (STArr a b) -> Tuple2 (WfSTy sig tvCount SL0 a) (WfSTy sig tvCount lvl b)
wfExtractArr (WfSTArr wa wb) = (wa, wb)
wfExtractArr (WfST0To1 (WfSTArr wa wb)) = (wa, WfST0To1 wb)

-- | Extract 'WfSTy' body of 'STAllSize'.
wfExtractAllSize :: WfSTy sig tvCount lvl (STAllSize b) -> WfSTy sig tvCount lvl b
wfExtractAllSize (WfSTAllSize wb) = wb
wfExtractAllSize (WfST0To1 (WfSTAllSize wb)) = WfST0To1 wb

-- | Extract 'WfSTy' body of 'STLtArr'.
wfExtractLtArr :: WfSTy sig tvCount lvl (STLtArr i s b) -> WfSTy sig tvCount lvl b
wfExtractLtArr (WfSTLtArr wb) = wb
wfExtractLtArr (WfST0To1 (WfSTLtArr wb)) = WfST0To1 wb

-- | Extract 'WfSTy' body of 'STLeArr'.
wfExtractLeArr :: WfSTy sig tvCount lvl (STLeArr s1 s2 b) -> WfSTy sig tvCount lvl b
wfExtractLeArr (WfSTLeArr wb) = wb
wfExtractLeArr (WfST0To1 (WfSTLeArr wb)) = WfST0To1 wb

-- | Extract 'WfSTy' body of 'STDelayed'.
wfExtractDelayed :: WfSTy sig tvCount SL0 (STDelayed s b) -> WfSTy sig tvCount SL0 b
wfExtractDelayed (WfSTDelayed wb) = wb

-- | Extract 'WfSTy' element of 'STList'.
wfExtractList :: WfSTy sig tvCount SL0 (STList s a) -> WfSTy sig tvCount SL0 a
wfExtractList (WfSTList wa) = wa

-- | Extract 'WfSTy' body of 'STAllType'.
wfExtractAllType :: WfSTy sig tvCount SL1 (STAllType b) -> WfSTy sig (Succ tvCount) SL1 b
wfExtractAllType (WfSTAllType wb) = wb
wfExtractAllType (WfST0To1 w) = case w of {}

-- | Pointwise 'SL1' well-formedness of a typing context @g@.
type WfCtx :: SSig -> Nat -> STyCtx -> Type
data WfCtx sig tvCount g where
    WfCtxNil :: WfCtx sig tvCount []
    WfCtxCons :: WfSTy sig tvCount SL1 a -> WfCtx sig tvCount g -> WfCtx sig tvCount (a : g)

-- | Size shifting preserves 'WfCtx'.
wfCtxShift :: foreach (c :: Nat) -> WfCtx sig tvCount g -> WfCtx sig tvCount (shiftSTysSize c g)
wfCtxShift _ WfCtxNil = WfCtxNil
wfCtxShift c (WfCtxCons w rest) = WfCtxCons (wfShiftSTySize c w) (wfCtxShift c rest)

-- | Type shifting preserves 'WfCtx'.
wfCtxShiftType :: foreach (c :: Nat) (tvCount :: Nat) (g :: STyCtx) -> WfCtx sig tvCount g -> WfCtx sig (Succ tvCount) (shiftSTysType c g)
wfCtxShiftType _ _ [] WfCtxNil = WfCtxNil
wfCtxShiftType c tvCount (a : g) (WfCtxCons w rest) =
    WfCtxCons (wfShiftSTyType c tvCount a w) (wfCtxShiftType c tvCount g rest)

-- | Every well-typed sized expression has a well-formed type at its 'SLevel'.
shasTypeWf ::
    foreach (tvCount :: Nat) (g :: STyCtx) (lvl :: SLevel) (a :: STy) ->
    WfCtx sig tvCount g ->
    SHasType sig sctx tvCount g lvl e a ->
    WfSTy sig tvCount lvl a
shasTypeWf tvCount g lvl a wg deriv = case deriv of
    STyVar _ wf -> wf
    STySubLevel d -> WfST0To1 (shasTypeWf tvCount g SL0 a wg d)
    STyUnit -> WfSTUnit
    STyBool -> WfSTBool
    STyIf _ dt _ -> shasTypeWf tvCount g lvl a wg dt
    STyZero -> WfSTNat
    STySucc _ -> WfSTNat
    STyNatCase _ dz _ -> shasTypeWf tvCount g lvl a wg dz
    STyPair da db -> case a of
        STProd ta tb -> WfSTProd (shasTypeWf tvCount g SL0 ta wg da) (shasTypeWf tvCount g SL0 tb wg db)
    STyFst tb dp -> case wfExtractProd (shasTypeWf tvCount g SL0 (STProd a tb) wg dp) of
        (wa, _) -> wa
    STySnd ta dp -> case wfExtractProd (shasTypeWf tvCount g SL0 (STProd ta a) wg dp) of
        (_, wb) -> wb
    STyLam wfa db -> case a of
        STArr ta tb -> WfSTArr wfa (shasTypeWf tvCount (ta : g) lvl tb (WfCtxCons (WfST0To1 wfa) wg) db)
    STyApp ta df _ -> case wfExtractArr (shasTypeWf tvCount g lvl (STArr ta a) wg df) of
        (_, wb) -> wb
    STyLet lvl1 ta de db ->
        let wa = shasTypeWf tvCount g lvl1 ta wg de
         in shasTypeWf tvCount (ta : g) lvl a (WfCtxCons (wfLiftTo1 lvl1 wa) wg) db
    STySLam db -> case a of
        STAllSize b -> WfSTAllSize (shasTypeWf tvCount (shiftSTysSize Zero g) lvl b (wfCtxShift Zero wg) db)
    STySApp b r df ->
        wfSubstSTySize Zero r (wfExtractAllSize (shasTypeWf tvCount g lvl (STAllSize b) wg df))
    STyLtLam db -> case a of
        STLtArr _ _ b -> WfSTLtArr (shasTypeWf tvCount g lvl b wg db)
    STyLtApp i s _ df ->
        wfExtractLtArr (shasTypeWf tvCount g lvl (STLtArr i s a) wg df)
    STyLeLam db -> case a of
        STLeArr _ _ b -> WfSTLeArr (shasTypeWf tvCount g lvl b wg db)
    STyLeApp s1 s2 _ df ->
        wfExtractLeArr (shasTypeWf tvCount g lvl (STLeArr s1 s2 a) wg df)
    STyDelay db -> case a of
        STDelayed _ b -> WfSTDelayed (shasTypeWf tvCount (shiftSTysSize Zero g) SL0 b (wfCtxShift Zero wg) db)
    STyForce s b j _ de ->
        wfSubstSTySize Zero j (wfExtractDelayed (shasTypeWf tvCount g SL0 (STDelayed s b) wg de))
    STyNil wfa -> WfSTList wfa
    STyCons _ _ dx _ -> case a of
        STList _ ta -> WfSTList (shasTypeWf tvCount g SL0 ta wg dx)
    STyListCase _ _ _ dNil _ -> shasTypeWf tvCount g lvl a wg dNil
    STyConMu ld _ eqLen was _ _ _ -> WfSTMu ld eqLen was
    STyCaseMu _ _ _ _ _ _ wfr _ _ -> wfr
    STyConNu ld _ eqLen was _ -> WfSTNu ld eqLen was
    STyCaseNu _ _ _ _ _ _ wfr _ _ -> wfr
    STyCoerceSize _ _ wfb _ -> wfb
    STyCloseCo ld eqLen was _ -> WfSTNu ld eqLen was
    STyAbsurdSize _ _ wfa -> wfa
    STyFixSize wfBody _ -> WfSTAllSize wfBody
    STyTLam db -> case a of
        STAllType b -> WfSTAllType (shasTypeWf (Succ tvCount) (shiftSTysType Zero g) SL1 b (wfCtxShiftType Zero tvCount g wg) db)
    STyTApp b u wfu df ->
        wfSubstSTyType Zero tvCount u b LEZero wfu (wfExtractAllType (shasTypeWf tvCount g SL1 (STAllType b) wg df))

-- | @nthSTy (shiftSTysSize c args) x :~: shiftSTySize c (nthSTy args x)@.
nthShiftSTysSize ::
    foreach (c :: Nat) (args :: List STy) ->
    LTNat x arity ->
    lenSTys args :~: arity ->
    nthSTy (shiftSTysSize c args) x :~: shiftSTySize c (nthSTy args x)
nthShiftSTysSize _ (_ : _) (LESucc LEZero) Refl = Refl
nthShiftSTysSize c (_ : args) (LESucc (LESucc lt)) Refl = nthShiftSTysSize c args (LESucc lt) Refl

-- | Monus subtraction returning @Just (x - k)@ when @k <= x@, and 'Nothing' when @x < k@.
subNat :: Nat -> Nat -> Maybe Nat
subNat Zero x = Just x
subNat (Succ _) Zero = Nothing
subNat (Succ k) (Succ x) = subNat k x

-- | Select between keeping bound variable @x@ or looking up @ts[remX]@.
instSTyTypesVarRes :: List STy -> Nat -> Maybe Nat -> STy
instSTyTypesVarRes _ x Nothing = STVar x
instSTyTypesVarRes ts _ (Just remX) = nthSTy ts remX

-- | @x < k@ implies @subNat k x :~: Nothing@.
subNatLt :: foreach (k :: Nat) (x :: Nat) -> LTNat x k -> subNat k x :~: Nothing
subNatLt Zero _ lt = case lt of {}
subNatLt (Succ _) Zero _ = Refl
subNatLt (Succ k) (Succ x) (LESucc lt) = subNatLt k x lt

-- | @subNat k k :~: Just Zero@.
subNatEq :: foreach (k :: Nat) -> subNat k k :~: Just Zero
subNatEq Zero = Refl
subNatEq (Succ k) = subNatEq k

-- | @subNat k (plusN k r) :~: Just r@.
subNatPlus :: foreach (k :: Nat) (r :: Nat) -> subNat k (plusN k r) :~: Just r
subNatPlus Zero _ = Refl
subNatPlus (Succ k) r = subNatPlus k r

-- | View witnessing @subNat k x = Just r@ and @subNat k (Succ x) = Just (Succ r)@ with @r < tvCount@.
data SubNatGe (k :: Nat) (x :: Nat) (tvCount :: Nat) where
    MkSubNatGe ::
        forall k x tvCount.
        foreach (r :: Nat) ->
        subNat k x :~: Just r ->
        subNat k (Succ x) :~: Just (Succ r) ->
        LTNat r tvCount ->
        SubNatGe k x tvCount

-- | Extract 'SubNatGe' from @k <= x@ and @x < plusN k tvCount@.
subNatGeLt :: foreach (k :: Nat) (x :: Nat) -> LE k x -> LTNat x (plusN k tvCount) -> SubNatGe k x tvCount
subNatGeLt Zero x _ lt = MkSubNatGe x Refl Refl lt
subNatGeLt (Succ _) Zero le _ = case le of {}
subNatGeLt (Succ k) (Succ x) (LESucc le) (LESucc lt) =
    case subNatGeLt k x le lt of
        MkSubNatGe r eq eqS ltR -> MkSubNatGe r eq eqS ltR

-- | Unbounded view witnessing @subNat k x = Just r@ and @subNat k (Succ x) = Just (Succ r)@.
data SubNatGeSimple (k :: Nat) (x :: Nat) where
    MkSubNatGeSimple ::
        forall k x.
        foreach (r :: Nat) ->
        subNat k x :~: Just r ->
        subNat k (Succ x) :~: Just (Succ r) ->
        SubNatGeSimple k x

-- | Extract 'SubNatGeSimple' from @k <= x@.
subNatGe :: foreach (k :: Nat) (x :: Nat) -> LE k x -> SubNatGeSimple k x
subNatGe Zero x _ = MkSubNatGeSimple x Refl Refl
subNatGe (Succ _) Zero le = case le of {}
subNatGe (Succ k) (Succ x) (LESucc le) =
    case subNatGe k x le of
        MkSubNatGeSimple r eq eqS -> MkSubNatGeSimple r eq eqS

-- | Size shifting commutes with 'nthSTy'.
shiftSizeNth :: foreach (c :: Nat) (ts :: List STy) (i :: Nat) -> shiftSTySize c (nthSTy ts i) :~: nthSTy (shiftSTysSize c ts) i
shiftSizeNth _ [] _ = Refl
shiftSizeNth _ (_ : _) Zero = Refl
shiftSizeNth c (_ : rest) (Succ i) = shiftSizeNth c rest i

-- | Size substitution commutes with 'nthSTy'.
substSizeNth :: foreach (c :: Nat) (r :: SizeExpr) (ts :: List STy) (i :: Nat) -> substSTySize c r (nthSTy ts i) :~: nthSTy (substSTysSize c r ts) i
substSizeNth _ _ [] _ = Refl
substSizeNth _ _ (_ : _) Zero = Refl
substSizeNth c r (_ : rest) (Succ i) = substSizeNth c r rest i

-- | Parallel substitution of closed 'SL0' payload types @ts@ into an 'STy'.
instSTyTypes :: Nat -> List STy -> STy -> STy
instSTyTypes k ts (STVar x) = instSTyTypesVarRes ts x (subNat k x)
instSTyTypes _ _ STUnit = STUnit
instSTyTypes _ _ STBool = STBool
instSTyTypes _ _ STNat = STNat
instSTyTypes k ts (STProd a b) = STProd (instSTyTypes k ts a) (instSTyTypes k ts b)
instSTyTypes k ts (STArr a b) = STArr (instSTyTypes k ts a) (instSTyTypes k ts b)
instSTyTypes k ts (STAllSize b) = STAllSize (instSTyTypes k (shiftSTysSize Zero ts) b)
instSTyTypes k ts (STLtArr i s b) = STLtArr i s (instSTyTypes k ts b)
instSTyTypes k ts (STLeArr s1 s2 b) = STLeArr s1 s2 (instSTyTypes k ts b)
instSTyTypes k ts (STDelayed s b) = STDelayed s (instSTyTypes k (shiftSTysSize Zero ts) b)
instSTyTypes k ts (STList s a) = STList s (instSTyTypes k ts a)
instSTyTypes k ts (STMu d s as) = STMu d s (instSTysTypes k ts as)
instSTyTypes k ts (STNu d s as) = STNu d s (instSTysTypes k ts as)
instSTyTypes k ts (STAllType b) = STAllType (instSTyTypes (Succ k) ts b)

-- | Pointwise 'instSTyTypes'.
instSTysTypes :: Nat -> List STy -> List STy -> List STy
instSTysTypes _ _ [] = []
instSTysTypes k ts (a : as) = instSTyTypes k ts a : instSTysTypes k ts as

-- | Length preservation of 'instSTysTypes'.
lenInstSTysTypes :: foreach (k :: Nat) (ts :: List STy) (as :: List STy) -> lenSTys (instSTysTypes k ts as) :~: lenSTys as
lenInstSTysTypes _ _ [] = Refl
lenInstSTysTypes k ts (_ : as) = case lenInstSTysTypes k ts as of Refl -> Refl

-- | Environment of @tvCount@ closed well-formed 'SL0' types.
type TSubEnv :: SSig -> Nat -> List STy -> Type
data TSubEnv sig tvCount ts where
    TSNil :: TSubEnv sig Zero []
    TSCons ::
        forall sig tvCount ts.
        foreach (u :: STy) ->
        WfSTy sig Zero SL0 u ->
        TSubEnv sig tvCount ts ->
        TSubEnv sig (Succ tvCount) (u : ts)

-- | Size-shift every type in a 'TSubEnv'.
shiftTSubEnv :: foreach (c :: Nat) -> TSubEnv sig tvCount ts -> TSubEnv sig tvCount (shiftSTysSize c ts)
shiftTSubEnv _ TSNil = TSNil
shiftTSubEnv c (TSCons u wfu rest) = TSCons (shiftSTySize c u) (wfShiftSTySize c wfu) (shiftTSubEnv c rest)

-- | Closed 'SL0' types are invariant under 'shiftSTyType'.
wfClosedShiftType :: foreach (c :: Nat) -> WfSTy sig Zero SL0 t -> shiftSTyType c t :~: t
wfClosedShiftType _ (WfSTVar lt) = case notLtZero lt of {}
wfClosedShiftType _ WfSTUnit = Refl
wfClosedShiftType _ WfSTBool = Refl
wfClosedShiftType _ WfSTNat = Refl
wfClosedShiftType c (WfSTProd wa wb) = case wfClosedShiftType c wa of
    Refl -> case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTArr wa wb) = case wfClosedShiftType c wa of
    Refl -> case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTAllSize wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTLtArr wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTLeArr wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTDelayed wb) = case wfClosedShiftType c wb of Refl -> Refl
wfClosedShiftType c (WfSTList wa) = case wfClosedShiftType c wa of Refl -> Refl
wfClosedShiftType c (WfSTMu _ _ was) = case wfClosedShiftTypes c was of Refl -> Refl
wfClosedShiftType c (WfSTNu _ _ was) = case wfClosedShiftTypes c was of Refl -> Refl

-- | Pointwise 'wfClosedShiftType'.
wfClosedShiftTypes :: foreach (c :: Nat) -> WfSTys sig Zero ts -> shiftSTysType c ts :~: ts
wfClosedShiftTypes _ WfSTysNil = Refl
wfClosedShiftTypes c (WfSTysCons wt wts) = case wfClosedShiftType c wt of
    Refl -> case wfClosedShiftTypes c wts of Refl -> Refl

-- | Closed 'SL0' types are invariant under 'substSTyType'.
wfClosedSubstType :: foreach (c :: Nat) (u :: STy) -> WfSTy sig Zero SL0 t -> substSTyType c u t :~: t
wfClosedSubstType _ _ (WfSTVar lt) = case notLtZero lt of {}
wfClosedSubstType _ _ WfSTUnit = Refl
wfClosedSubstType _ _ WfSTBool = Refl
wfClosedSubstType _ _ WfSTNat = Refl
wfClosedSubstType c u (WfSTProd wa wb) = case wfClosedSubstType c u wa of
    Refl -> case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTArr wa wb) = case wfClosedSubstType c u wa of
    Refl -> case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTAllSize wb) = case wfClosedSubstType c (shiftSTySize Zero u) wb of Refl -> Refl
wfClosedSubstType c u (WfSTLtArr wb) = case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTLeArr wb) = case wfClosedSubstType c u wb of Refl -> Refl
wfClosedSubstType c u (WfSTDelayed wb) = case wfClosedSubstType c (shiftSTySize Zero u) wb of Refl -> Refl
wfClosedSubstType c u (WfSTList wa) = case wfClosedSubstType c u wa of Refl -> Refl
wfClosedSubstType c u (WfSTMu _ _ was) = case wfClosedSubstTypes c u was of Refl -> Refl
wfClosedSubstType c u (WfSTNu _ _ was) = case wfClosedSubstTypes c u was of Refl -> Refl

-- | Pointwise 'wfClosedSubstType'.
wfClosedSubstTypes :: foreach (c :: Nat) (u :: STy) -> WfSTys sig Zero ts -> substSTysType c u ts :~: ts
wfClosedSubstTypes _ _ WfSTysNil = Refl
wfClosedSubstTypes c u (WfSTysCons wt wts) = case wfClosedSubstType c u wt of
    Refl -> case wfClosedSubstTypes c u wts of Refl -> Refl

-- | Look up a well-formed closed type from 'TSubEnv'.
lookupTSub :: LTNat x tvCount -> TSubEnv sig tvCount ts -> WfSTy sig Zero SL0 (nthSTy ts x)
lookupTSub (LESucc LEZero) (TSCons _ w _) = w
lookupTSub (LESucc (LESucc lt)) (TSCons _ _ rest) = lookupTSub (LESucc lt) rest

-- | Lift a closed 'SL0' type to any @tvCount@.
wfZeroToAny :: WfSTy sig Zero SL0 t -> WfSTy sig tvCount SL0 t
wfZeroToAny (WfSTVar lt) = case notLtZero lt of {}
wfZeroToAny WfSTUnit = WfSTUnit
wfZeroToAny WfSTBool = WfSTBool
wfZeroToAny WfSTNat = WfSTNat
wfZeroToAny (WfSTProd wa wb) = WfSTProd (wfZeroToAny wa) (wfZeroToAny wb)
wfZeroToAny (WfSTArr wa wb) = WfSTArr (wfZeroToAny wa) (wfZeroToAny wb)
wfZeroToAny (WfSTAllSize wb) = WfSTAllSize (wfZeroToAny wb)
wfZeroToAny (WfSTLtArr wb) = WfSTLtArr (wfZeroToAny wb)
wfZeroToAny (WfSTLeArr wb) = WfSTLeArr (wfZeroToAny wb)
wfZeroToAny (WfSTDelayed wb) = WfSTDelayed (wfZeroToAny wb)
wfZeroToAny (WfSTList wa) = WfSTList (wfZeroToAny wa)
wfZeroToAny (WfSTMu ld eqLen was) = WfSTMu ld eqLen (wfZeroToAnyList was)
wfZeroToAny (WfSTNu ld eqLen was) = WfSTNu ld eqLen (wfZeroToAnyList was)

-- | Pointwise 'wfZeroToAny'.
wfZeroToAnyList :: WfSTys sig Zero ts -> WfSTys sig tvCount ts
wfZeroToAnyList WfSTysNil = WfSTysNil
wfZeroToAnyList (WfSTysCons w ws) = WfSTysCons (wfZeroToAny w) (wfZeroToAnyList ws)

-- | 'instSTyTypes' preserves 'WfSTy' while closing @tvCount@ variables down to @k@.
wfInstSTyTypes ::
    foreach (k :: Nat) (ts :: List STy) (t :: STy) ->
    TSubEnv sig tvCount ts ->
    WfSTy sig (plusN k tvCount) lvl t ->
    WfSTy sig k lvl (instSTyTypes k ts t)
wfInstSTyTypes k ts (STVar x) tenv (WfSTVar lt) = case dich k x of
    DichGt ltXK -> case subNatLt k x ltXK of Refl -> WfSTVar ltXK
    DichLe leKX -> case subNatGeLt k x leKX lt of
        MkSubNatGe _ eq _ ltR -> case eq of Refl -> wfZeroToAny (lookupTSub ltR tenv)
wfInstSTyTypes _ _ STUnit _ WfSTUnit = WfSTUnit
wfInstSTyTypes _ _ STBool _ WfSTBool = WfSTBool
wfInstSTyTypes _ _ STNat _ WfSTNat = WfSTNat
wfInstSTyTypes k ts (STProd a b) tenv (WfSTProd wa wb) =
    WfSTProd (wfInstSTyTypes k ts a tenv wa) (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STArr a b) tenv (WfSTArr wa wb) =
    WfSTArr (wfInstSTyTypes k ts a tenv wa) (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STAllSize b) tenv (WfSTAllSize wb) =
    WfSTAllSize (wfInstSTyTypes k (shiftSTysSize Zero ts) b (shiftTSubEnv Zero tenv) wb)
wfInstSTyTypes k ts (STLtArr _ _ b) tenv (WfSTLtArr wb) =
    WfSTLtArr (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STLeArr _ _ b) tenv (WfSTLeArr wb) =
    WfSTLeArr (wfInstSTyTypes k ts b tenv wb)
wfInstSTyTypes k ts (STDelayed _ b) tenv (WfSTDelayed wb) =
    WfSTDelayed (wfInstSTyTypes k (shiftSTysSize Zero ts) b (shiftTSubEnv Zero tenv) wb)
wfInstSTyTypes k ts (STList _ a) tenv (WfSTList wa) =
    WfSTList (wfInstSTyTypes k ts a tenv wa)
wfInstSTyTypes k ts (STMu _ _ as) tenv (WfSTMu ld eqLen was) =
    WfSTMu ld (case lenInstSTysTypes k ts as of Refl -> eqLen) (wfInstSTysTypes k ts as tenv was)
wfInstSTyTypes k ts (STNu _ _ as) tenv (WfSTNu ld eqLen was) =
    WfSTNu ld (case lenInstSTysTypes k ts as of Refl -> eqLen) (wfInstSTysTypes k ts as tenv was)
wfInstSTyTypes k ts (STAllType b) tenv (WfSTAllType wb) =
    WfSTAllType (wfInstSTyTypes (Succ k) ts b tenv wb)
wfInstSTyTypes k ts t tenv (WfST0To1 w) = WfST0To1 (wfInstSTyTypes k ts t tenv w)

-- | Pointwise 'wfInstSTyTypes'.
wfInstSTysTypes ::
    foreach (k :: Nat) (ts :: List STy) (as :: List STy) ->
    TSubEnv sig tvCount ts ->
    WfSTys sig (plusN k tvCount) as ->
    WfSTys sig k (instSTysTypes k ts as)
wfInstSTysTypes _ _ [] _ WfSTysNil = WfSTysNil
wfInstSTysTypes k ts (a : as) tenv (WfSTysCons wa was) =
    WfSTysCons (wfInstSTyTypes k ts a tenv wa) (wfInstSTysTypes k ts as tenv was)

-- | Helper: @instSTyTypes k (u : ts) (shiftSTyType k t) :~: instSTyTypes k ts t@.
instSTyTypesShiftType ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (t :: STy) ->
    instSTyTypes k (u : ts) (shiftSTyType k t) :~: instSTyTypes k ts t
instSTyTypesShiftType k _ _ (STVar x) = case dich k x of
    DichGt ltXK -> case shiftVarLt k x ltXK of
        Refl -> case subNatLt k x ltXK of Refl -> Refl
    DichLe leKX -> case shiftVarGe k x leKX of
        Refl -> case subNatGe k x leKX of
            MkSubNatGeSimple _ eq eqS -> case eq of
                Refl -> case eqS of Refl -> Refl
instSTyTypesShiftType _ _ _ STUnit = Refl
instSTyTypesShiftType _ _ _ STBool = Refl
instSTyTypesShiftType _ _ _ STNat = Refl
instSTyTypesShiftType k u ts (STProd a b) = case instSTyTypesShiftType k u ts a of
    Refl -> case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STArr a b) = case instSTyTypesShiftType k u ts a of
    Refl -> case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STAllSize b) = case instSTyTypesShiftType k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b of Refl -> Refl
instSTyTypesShiftType k u ts (STLtArr _ _ b) = case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STLeArr _ _ b) = case instSTyTypesShiftType k u ts b of Refl -> Refl
instSTyTypesShiftType k u ts (STDelayed _ b) = case instSTyTypesShiftType k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b of Refl -> Refl
instSTyTypesShiftType k u ts (STList _ a) = case instSTyTypesShiftType k u ts a of Refl -> Refl
instSTyTypesShiftType k u ts (STMu _ _ as) = case instSTysTypesShiftType k u ts as of Refl -> Refl
instSTyTypesShiftType k u ts (STNu _ _ as) = case instSTysTypesShiftType k u ts as of Refl -> Refl
instSTyTypesShiftType k u ts (STAllType b) = case instSTyTypesShiftType (Succ k) u ts b of Refl -> Refl

-- | Pointwise 'instSTyTypesShiftType'.
instSTysTypesShiftType ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (as :: List STy) ->
    instSTysTypes k (u : ts) (shiftSTysType k as) :~: instSTysTypes k ts as
instSTysTypesShiftType _ _ _ [] = Refl
instSTysTypesShiftType k u ts (a : as) = case instSTyTypesShiftType k u ts a of
    Refl -> case instSTysTypesShiftType k u ts as of Refl -> Refl

-- | Substituting a closed 'SL0' type into 'instSTyTypes (Succ k) ts t' extends @ts@.
substInstSTyTypes ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (t :: STy) ->
    WfSTy sig Zero SL0 u ->
    TSubEnv sig tvCount ts ->
    WfSTy sig (Succ (plusN k tvCount)) lvl t ->
    substSTyType k u (instSTyTypes (Succ k) ts t) :~: instSTyTypes k (u : ts) t
substInstSTyTypes k u _ (STVar x) _ tenv (WfSTVar lt) = case tri x k of
    TriLt ltXK -> case subNatLt (Succ k) x (leSuccR ltXK) of
        Refl -> case subNatLt k x ltXK of
            Refl -> case thickLt k x ltXK of Refl -> Refl
    TriEq Refl -> case subNatLt (Succ k) k (leRefl (Succ k)) of
        Refl -> case subNatEq k of
            Refl -> case thickEq k of Refl -> Refl
    TriGt m Refl leKM -> case lt of
        LESucc ltM -> case subNatGeLt k m leKM ltM of
            MkSubNatGe _ eq eqS ltR -> case eq of
                Refl -> case eqS of
                    Refl -> wfClosedSubstType k u (lookupTSub ltR tenv)
substInstSTyTypes _ _ _ STUnit _ _ WfSTUnit = Refl
substInstSTyTypes _ _ _ STBool _ _ WfSTBool = Refl
substInstSTyTypes _ _ _ STNat _ _ WfSTNat = Refl
substInstSTyTypes k u ts (STProd a b) wfu tenv (WfSTProd wa wb) =
    case substInstSTyTypes k u ts a wfu tenv wa of
        Refl -> case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STArr a b) wfu tenv (WfSTArr wa wb) =
    case substInstSTyTypes k u ts a wfu tenv wa of
        Refl -> case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STAllSize b) wfu tenv (WfSTAllSize wb) =
    case substInstSTyTypes k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b (wfShiftSTySize Zero wfu) (shiftTSubEnv Zero tenv) wb of
        Refl -> Refl
substInstSTyTypes k u ts (STLtArr _ _ b) wfu tenv (WfSTLtArr wb) =
    case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STLeArr _ _ b) wfu tenv (WfSTLeArr wb) =
    case substInstSTyTypes k u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts (STDelayed _ b) wfu tenv (WfSTDelayed wb) =
    case substInstSTyTypes k (shiftSTySize Zero u) (shiftSTysSize Zero ts) b (wfShiftSTySize Zero wfu) (shiftTSubEnv Zero tenv) wb of
        Refl -> Refl
substInstSTyTypes k u ts (STList _ a) wfu tenv (WfSTList wa) =
    case substInstSTyTypes k u ts a wfu tenv wa of Refl -> Refl
substInstSTyTypes k u ts (STMu _ _ as) wfu tenv (WfSTMu _ _ was) =
    case substInstSTysTypes k u ts as wfu tenv was of Refl -> Refl
substInstSTyTypes k u ts (STNu _ _ as) wfu tenv (WfSTNu _ _ was) =
    case substInstSTysTypes k u ts as wfu tenv was of Refl -> Refl
substInstSTyTypes k u ts (STAllType b) wfu tenv (WfSTAllType wb) =
    case wfClosedShiftType Zero wfu of
        Refl -> case substInstSTyTypes (Succ k) u ts b wfu tenv wb of Refl -> Refl
substInstSTyTypes k u ts t wfu tenv (WfST0To1 w) = substInstSTyTypes k u ts t wfu tenv w

-- | Pointwise 'substInstSTyTypes'.
substInstSTysTypes ::
    foreach (k :: Nat) (u :: STy) (ts :: List STy) (as :: List STy) ->
    WfSTy sig Zero SL0 u ->
    TSubEnv sig tvCount ts ->
    WfSTys sig (Succ (plusN k tvCount)) as ->
    substSTysType k u (instSTysTypes (Succ k) ts as) :~: instSTysTypes k (u : ts) as
substInstSTysTypes _ _ _ [] _ _ WfSTysNil = Refl
substInstSTysTypes k u ts (a : as) wfu tenv (WfSTysCons wa was) =
    case substInstSTyTypes k u ts a wfu tenv wa of
        Refl -> case substInstSTysTypes k u ts as wfu tenv was of Refl -> Refl

-- | Size shifting commutes with 'instSTyTypes'.
shiftSizeInstSTyTypes ::
    foreach (c :: Nat) (k :: Nat) (ts :: List STy) (t :: STy) ->
    shiftSTySize c (instSTyTypes k ts t) :~: instSTyTypes k (shiftSTysSize c ts) (shiftSTySize c t)
shiftSizeInstSTyTypes c k ts (STVar x) = goRes c ts x (subNat k x)
  where
    goRes ::
        foreach (c0 :: Nat) (ts0 :: List STy) (x0 :: Nat) (m :: Maybe Nat) ->
        shiftSTySize c0 (instSTyTypesVarRes ts0 x0 m) :~: instSTyTypesVarRes (shiftSTysSize c0 ts0) x0 m
    goRes _ _ _ Nothing = Refl
    goRes c0 ts0 _ (Just remX) = shiftSizeNth c0 ts0 remX
shiftSizeInstSTyTypes _ _ _ STUnit = Refl
shiftSizeInstSTyTypes _ _ _ STBool = Refl
shiftSizeInstSTyTypes _ _ _ STNat = Refl
shiftSizeInstSTyTypes c k ts (STProd a b) = case shiftSizeInstSTyTypes c k ts a of
    Refl -> case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STArr a b) = case shiftSizeInstSTyTypes c k ts a of
    Refl -> case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STAllSize b) =
    case shiftSizeInstSTyTypes (Succ c) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftShiftSTysSize @Zero @c LEZero ts of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STLtArr _ _ b) = case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STLeArr _ _ b) = case shiftSizeInstSTyTypes c k ts b of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STDelayed _ b) =
    case shiftSizeInstSTyTypes (Succ c) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftShiftSTysSize @Zero @c LEZero ts of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STList _ a) = case shiftSizeInstSTyTypes c k ts a of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STMu _ _ as) = case shiftSizeInstSTysTypes c k ts as of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STNu _ _ as) = case shiftSizeInstSTysTypes c k ts as of Refl -> Refl
shiftSizeInstSTyTypes c k ts (STAllType b) = case shiftSizeInstSTyTypes c (Succ k) ts b of Refl -> Refl

-- | Pointwise 'shiftSizeInstSTyTypes'.
shiftSizeInstSTysTypes ::
    foreach (c :: Nat) (k :: Nat) (ts :: List STy) (as :: List STy) ->
    shiftSTysSize c (instSTysTypes k ts as) :~: instSTysTypes k (shiftSTysSize c ts) (shiftSTysSize c as)
shiftSizeInstSTysTypes _ _ _ [] = Refl
shiftSizeInstSTysTypes c k ts (a : as) = case shiftSizeInstSTyTypes c k ts a of
    Refl -> case shiftSizeInstSTysTypes c k ts as of Refl -> Refl

-- | Size substitution commutes with 'instSTyTypes'.
substSizeInstSTyTypes ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (ts :: List STy) (t :: STy) ->
    substSTySize c r (instSTyTypes k ts t) :~: instSTyTypes k (substSTysSize c r ts) (substSTySize c r t)
substSizeInstSTyTypes c r k ts (STVar x) = goRes c r ts x (subNat k x)
  where
    goRes ::
        foreach (c0 :: Nat) (r0 :: SizeExpr) (ts0 :: List STy) (x0 :: Nat) (m :: Maybe Nat) ->
        substSTySize c0 r0 (instSTyTypesVarRes ts0 x0 m) :~: instSTyTypesVarRes (substSTysSize c0 r0 ts0) x0 m
    goRes _ _ _ _ Nothing = Refl
    goRes c0 r0 ts0 _ (Just remX) = substSizeNth c0 r0 ts0 remX
substSizeInstSTyTypes _ _ _ _ STUnit = Refl
substSizeInstSTyTypes _ _ _ _ STBool = Refl
substSizeInstSTyTypes _ _ _ _ STNat = Refl
substSizeInstSTyTypes c r k ts (STProd a b) = case substSizeInstSTyTypes c r k ts a of
    Refl -> case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STArr a b) = case substSizeInstSTyTypes c r k ts a of
    Refl -> case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STAllSize b) =
    case substSizeInstSTyTypes (Succ c) (shiftSize Zero r) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftSubstSTysSize Zero c LEZero r ts of Refl -> Refl
substSizeInstSTyTypes c r k ts (STLtArr _ _ b) = case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STLeArr _ _ b) = case substSizeInstSTyTypes c r k ts b of Refl -> Refl
substSizeInstSTyTypes c r k ts (STDelayed _ b) =
    case substSizeInstSTyTypes (Succ c) (shiftSize Zero r) k (shiftSTysSize Zero ts) b of
        Refl -> case shiftSubstSTysSize Zero c LEZero r ts of Refl -> Refl
substSizeInstSTyTypes c r k ts (STList _ a) = case substSizeInstSTyTypes c r k ts a of Refl -> Refl
substSizeInstSTyTypes c r k ts (STMu _ _ as) = case substSizeInstSTysTypes c r k ts as of Refl -> Refl
substSizeInstSTyTypes c r k ts (STNu _ _ as) = case substSizeInstSTysTypes c r k ts as of Refl -> Refl
substSizeInstSTyTypes c r k ts (STAllType b) = case substSizeInstSTyTypes c r (Succ k) ts b of Refl -> Refl

-- | Pointwise 'substSizeInstSTyTypes'.
substSizeInstSTysTypes ::
    foreach (c :: Nat) (r :: SizeExpr) (k :: Nat) (ts :: List STy) (as :: List STy) ->
    substSTysSize c r (instSTysTypes k ts as) :~: instSTysTypes k (substSTysSize c r ts) (substSTysSize c r as)
substSizeInstSTysTypes _ _ _ _ [] = Refl
substSizeInstSTysTypes c r k ts (a : as) = case substSizeInstSTyTypes c r k ts a of
    Refl -> case substSizeInstSTysTypes c r k ts as of Refl -> Refl

-- | @instSTyTypes Zero [] t :~: t@ when @t@ has zero free type variables.
instSTyTypesNil :: foreach (k :: Nat) (t :: STy) -> WfSTy sig k lvl t -> instSTyTypes k [] t :~: t
instSTyTypesNil k (STVar x) (WfSTVar lt) = case subNatLt k x lt of Refl -> Refl
instSTyTypesNil _ STUnit WfSTUnit = Refl
instSTyTypesNil _ STBool WfSTBool = Refl
instSTyTypesNil _ STNat WfSTNat = Refl
instSTyTypesNil k (STProd a b) (WfSTProd wa wb) = case instSTyTypesNil k a wa of
    Refl -> case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STArr a b) (WfSTArr wa wb) = case instSTyTypesNil k a wa of
    Refl -> case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STAllSize b) (WfSTAllSize wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STLtArr _ _ b) (WfSTLtArr wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STLeArr _ _ b) (WfSTLeArr wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STDelayed _ b) (WfSTDelayed wb) = case instSTyTypesNil k b wb of Refl -> Refl
instSTyTypesNil k (STList _ a) (WfSTList wa) = case instSTyTypesNil k a wa of Refl -> Refl
instSTyTypesNil k (STMu _ _ as) (WfSTMu _ _ was) = case instSTysTypesNil k as was of Refl -> Refl
instSTyTypesNil k (STNu _ _ as) (WfSTNu _ _ was) = case instSTysTypesNil k as was of Refl -> Refl
instSTyTypesNil k (STAllType b) (WfSTAllType wb) = case instSTyTypesNil (Succ k) b wb of Refl -> Refl
instSTyTypesNil k t (WfST0To1 w) = instSTyTypesNil k t w

-- | Pointwise 'instSTyTypesNil'.
instSTysTypesNil :: foreach (k :: Nat) (as :: List STy) -> WfSTys sig k as -> instSTysTypes k [] as :~: as
instSTysTypesNil _ [] WfSTysNil = Refl
instSTysTypesNil k (a : as) (WfSTysCons wa was) = case instSTyTypesNil k a wa of
    Refl -> case instSTysTypesNil k as was of Refl -> Refl

-- | Append two lists of types.
appendSTys :: List STy -> List STy -> List STy
appendSTys [] ys = ys
appendSTys (x : xs) ys = x : appendSTys xs ys

-- | @nthSTy (appendSTys xs ys) (lenSTys xs)@ looks up the head of @ys@.
nthAppendLen :: foreach (xs :: List STy) (y :: STy) (ys :: List STy) -> nthSTy (appendSTys xs (y : ys)) (lenSTys xs) :~: y
nthAppendLen [] _ _ = Refl
nthAppendLen (_ : xs) y ys = nthAppendLen xs y ys

-- | Instantiating 'paramVarsFrom' recovers the suffix argument list.
instParamVarsFrom ::
    foreach (k :: Nat) (s :: ExtSizeExpr) (pre :: List STy) (suf :: List STy) ->
    instSTysParams k (appendSTys pre suf) s (paramVarsFrom (lenSTys pre) (lenSTys suf)) :~: suf
instParamVarsFrom _ _ _ [] = Refl
instParamVarsFrom k s pre (y : suf) =
    case nthAppendLen pre y suf of
        Refl -> case appendSnoc pre y suf of
            Refl -> case lenAppendSnoc pre y of
                Refl -> case instParamVarsFrom k s (appendSTys pre [y]) suf of Refl -> Refl
  where
    appendSnoc :: foreach (a :: List STy) (x :: STy) (b :: List STy) -> appendSTys (appendSTys a [x]) b :~: appendSTys a (x : b)
    appendSnoc [] _ _ = Refl
    appendSnoc (_ : a) x b = case appendSnoc a x b of Refl -> Refl
    lenAppendSnoc :: foreach (a :: List STy) (x :: STy) -> lenSTys (appendSTys a [x]) :~: Succ (lenSTys a)
    lenAppendSnoc [] _ = Refl
    lenAppendSnoc (_ : a) x = case lenAppendSnoc a x of Refl -> Refl

-- | Instantiating 'paramVars arity' with @args@ of length @arity@ yields @args@.
instParamVars ::
    foreach (k :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    instSTysParams k args s (paramVars arity) :~: args
instParamVars k args s Refl = instParamVarsFrom k s [] args

-- | Helper: @nthSTy (instSTysTypes k ts args) x :~: instSTyTypes k ts (nthSTy args x)@.
nthInstSTysTypes ::
    foreach (k :: Nat) (ts :: List STy) (args :: List STy) ->
    LTNat x arity ->
    lenSTys args :~: arity ->
    instSTyTypes k ts (nthSTy args x) :~: nthSTy (instSTysTypes k ts args) x
nthInstSTysTypes _ _ (_ : _) (LESucc LEZero) Refl = Refl
nthInstSTysTypes k ts (_ : args) (LESucc (LESucc lt)) Refl = nthInstSTysTypes k ts args (LESucc lt) Refl

-- | Closed 'PosSTy sig d Zero Zero' is invariant under 'instSTyTypes'.
posZeroInstTypes ::
    foreach (k :: Nat) (ts :: List STy) ->
    PosSTy sig d Zero Zero f ->
    instSTyTypes k ts f :~: f
posZeroInstTypes _ _ (PSTVar lt) = case notLtZero lt of {}
posZeroInstTypes _ _ PSTUnit = Refl
posZeroInstTypes _ _ PSTBool = Refl
posZeroInstTypes _ _ PSTNat = Refl
posZeroInstTypes k ts (PSTProd a b) = case posZeroInstTypes k ts a of
    Refl -> case posZeroInstTypes k ts b of Refl -> Refl
posZeroInstTypes k ts (PSTArr a b) = case posZeroInstTypes k ts a of
    Refl -> case posZeroInstTypes k ts b of Refl -> Refl
posZeroInstTypes k ts (PSTList _ a) = case posZeroInstTypes k ts a of Refl -> Refl
posZeroInstTypes k ts (PSTMu _ _ _ _ xs) = case posZeroInstTypesList k ts xs of Refl -> Refl
posZeroInstTypes k ts (PSTNu _ _ _ _ xs) = case posZeroInstTypesList k ts xs of Refl -> Refl

-- | Pointwise 'posZeroInstTypes'.
posZeroInstTypesList ::
    foreach (k :: Nat) (ts :: List STy) ->
    PosSTys sig d Zero Zero fs ->
    instSTysTypes k ts fs :~: fs
posZeroInstTypesList _ _ PSTsNil = Refl
posZeroInstTypesList k ts (PSTsCons f fs) = case posZeroInstTypes k ts f of
    Refl -> case posZeroInstTypesList k ts fs of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instSTyParams' on 'PosSTy'.
instTypesInstPos ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    PosSTy sig d sd arity f ->
    instSTyTypes k ts (instSTyParams kp args s f) :~: instSTyParams kp (instSTysTypes k ts args) s f
instTypesInstPos k ts _ args _ eqLen (PSTVar lt) = nthInstSTysTypes k ts args lt eqLen
instTypesInstPos _ _ _ _ _ _ PSTUnit = Refl
instTypesInstPos _ _ _ _ _ _ PSTBool = Refl
instTypesInstPos _ _ _ _ _ _ PSTNat = Refl
instTypesInstPos k ts kp args s eqLen (PSTProd a b) = case instTypesInstPos k ts kp args s eqLen a of
    Refl -> case instTypesInstPos k ts kp args s eqLen b of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTArr a b) = case posZeroNoArgs kp args s a of
    Refl -> case posZeroNoArgs kp (instSTysTypes k ts args) s a of
        Refl -> case posZeroInstTypes k ts a of
            Refl -> case instTypesInstPos k ts kp args s eqLen b of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTList _ a) = case instTypesInstPos k ts kp args s eqLen a of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTMu _ _ _ _ xs) = case instTypesInstPosList k ts kp args s eqLen xs of Refl -> Refl
instTypesInstPos k ts kp args s eqLen (PSTNu _ _ _ _ xs) = case instTypesInstPosList k ts kp args s eqLen xs of Refl -> Refl

-- | Pointwise 'instTypesInstPos'.
instTypesInstPosList ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    PosSTys sig d sd arity fs ->
    instSTysTypes k ts (instSTysParams kp args s fs) :~: instSTysParams kp (instSTysTypes k ts args) s fs
instTypesInstPosList _ _ _ _ _ _ PSTsNil = Refl
instTypesInstPosList k ts kp args s eqLen (PSTsCons f fs) = case instTypesInstPos k ts kp args s eqLen f of
    Refl -> case instTypesInstPosList k ts kp args s eqLen fs of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instSTyParams' on 'MuFieldOk'.
instTypesInstMuField ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    MuFieldOk sig d arity hasEx f ->
    instSTyTypes k ts (instSTyParams kp args s f) :~: instSTyParams kp (instSTysTypes k ts args) s f
instTypesInstMuField k ts kp args s eqLen (MFBase pf) = instTypesInstPos k ts kp args s eqLen pf
instTypesInstMuField k ts kp args s eqLen (MFBaseEx _ pf) = instTypesInstPos k ts kp args s eqLen pf
instTypesInstMuField k ts kp args s eqLen MFSelf =
    case instParamVars kp args s eqLen of
        Refl -> case instParamVars kp (instSTysTypes k ts args) s (case lenInstSTysTypes k ts args of Refl -> eqLen) of Refl -> Refl
instTypesInstMuField k ts kp args s eqLen (MFListSelf _ pin) = case instTypesInstMuField k ts kp args s eqLen pin of Refl -> Refl
instTypesInstMuField k ts kp args s eqLen (MFProd pa pb) = case instTypesInstMuField k ts kp args s eqLen pa of
    Refl -> case instTypesInstMuField k ts kp args s eqLen pb of Refl -> Refl
instTypesInstMuField k ts kp args s eqLen (MFArr pa pb) = case posZeroNoArgs kp args s pa of
    Refl -> case posZeroNoArgs kp (instSTysTypes k ts args) s pa of
        Refl -> case posZeroInstTypes k ts pa of
            Refl -> case instTypesInstMuField k ts kp args s eqLen pb of Refl -> Refl

-- | Pointwise 'instTypesInstMuField'.
instTypesInstMuFields ::
    foreach (k :: Nat) (ts :: List STy) (kp :: Nat) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity hasEx fs ->
    instSTysTypes k ts (instSTysParams kp args s fs) :~: instSTysParams kp (instSTysTypes k ts args) s fs
instTypesInstMuFields _ _ _ _ _ _ MFsNil = Refl
instTypesInstMuFields k ts kp args s eqLen (MFsCons f fs) = case instTypesInstMuField k ts kp args s eqLen f of
    Refl -> case instTypesInstMuFields k ts kp args s eqLen fs of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instSTyParams Zero' on 'NuFieldOk'.
instTypesInstNuField ::
    foreach (k :: Nat) (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    NuFieldOk sig d arity f ->
    instSTyTypes k ts (instSTyParams Zero args s f) :~: instSTyParams Zero (instSTysTypes k ts args) s f
instTypesInstNuField k ts args s eqLen (NFBase _ pf) = instTypesInstPos k ts Zero args s eqLen pf
instTypesInstNuField k ts args s eqLen NFDelaySelf =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case lenShiftSTysSizeRaw Zero (instSTysTypes k ts args) of
            Refl -> case lenInstSTysTypes k ts args of
                Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) eqLen of
                    Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero (instSTysTypes k ts args)) (shiftExtSize Zero s) eqLen of
                        Refl -> case shiftSizeInstSTysTypes Zero k ts args of Refl -> Refl
instTypesInstNuField k ts args s eqLen (NFDelayArr pa) =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case lenShiftSTysSizeRaw Zero (instSTysTypes k ts args) of
            Refl -> case lenInstSTysTypes k ts args of
                Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) pa of
                    Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero (instSTysTypes k ts args)) (shiftExtSize Zero s) pa of
                        Refl -> case posZeroInstTypes k (shiftSTysSize Zero ts) pa of
                            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) eqLen of
                                Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero (instSTysTypes k ts args)) (shiftExtSize Zero s) eqLen of
                                    Refl -> case shiftSizeInstSTysTypes Zero k ts args of Refl -> Refl

-- | Pointwise 'instTypesInstNuField'.
instTypesInstNuFields ::
    foreach (k :: Nat) (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    NuFieldsOk sig d arity fs ->
    instSTysTypes k ts (instSTysParams Zero args s fs) :~: instSTysParams Zero (instSTysTypes k ts args) s fs
instTypesInstNuFields _ _ _ _ _ NFsNil = Refl
instTypesInstNuFields k ts args s eqLen (NFsCons f fs) = case instTypesInstNuField k ts args s eqLen f of
    Refl -> case instTypesInstNuFields k ts args s eqLen fs of Refl -> Refl

-- | 'instSTyTypes' distributes over 'sFunTys'.
instTypesFunTys ::
    foreach (k :: Nat) (ts :: List STy) (xs :: List STy) (r :: STy) ->
    instSTyTypes k ts (sFunTys xs r) :~: sFunTys (instSTysTypes k ts xs) (instSTyTypes k ts r)
instTypesFunTys _ _ [] _ = Refl
instTypesFunTys k ts (_ : xs) r = case instTypesFunTys k ts xs r of Refl -> Refl

-- | 'instSTyTypes' commutes with 'instConFields' on well-formed inductive constructors.
instTypesInstConMu ::
    foreach (ts :: List STy) (hasEx :: Bool) (args :: List STy) (s :: ExtSizeExpr) (j :: SizeExpr) (fs :: List STy) ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity hasEx fs ->
    instSTysTypes Zero ts (instConFields hasEx args s j fs) :~: instConFields hasEx (instSTysTypes Zero ts args) s j fs
instTypesInstConMu ts False args s _ _ eqLen mfs = instTypesInstMuFields Zero ts Zero args s eqLen mfs
instTypesInstConMu ts True args s j fs eqLen mfs =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case substSizeInstSTysTypes Zero j Zero (shiftSTysSize Zero ts) (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) fs) of
            Refl -> case substShiftSTysSize Zero j ts of
                Refl -> case instTypesInstMuFields Zero (shiftSTysSize Zero ts) (Succ Zero) (shiftSTysSize Zero args) (shiftExtSize Zero s) eqLen mfs of
                    Refl -> case shiftSizeInstSTysTypes Zero Zero ts args of Refl -> Refl

-- | 'instSTyTypes' commutes with 'conAltTy' on well-formed inductive constructors.
instTypesConAltMu ::
    foreach (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) (hasEx :: Bool) (fs :: List STy) (r :: STy) ->
    lenSTys args :~: arity ->
    MuFieldsOk sig d arity hasEx fs ->
    instSTyTypes Zero ts (conAltTy args s (MkSCon hasEx fs) r)
        :~: conAltTy (instSTysTypes Zero ts args) s (MkSCon hasEx fs) (instSTyTypes Zero ts r)
instTypesConAltMu ts args s False fs r eqLen mfs =
    case instTypesFunTys Zero ts (instConFields False args s Size0 fs) r of
        Refl -> case instTypesInstConMu ts False args s Size0 fs eqLen mfs of Refl -> Refl
instTypesConAltMu ts args s True fs r eqLen mfs =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instTypesFunTys Zero (shiftSTysSize Zero ts) (instConFields True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs) (shiftSTySize Zero r) of
            Refl -> case instTypesInstConMu (shiftSTysSize Zero ts) True (shiftSTysSize Zero args) (shiftExtSize Zero s) (SVar Zero) fs eqLen mfs of
                Refl -> case shiftSizeInstSTysTypes Zero Zero ts args of
                    Refl -> case shiftSizeInstSTyTypes Zero Zero ts r of Refl -> Refl

-- | 'instSTyTypes' commutes with 'conAltTy' on well-formed coinductive constructors.
instTypesConAltNu ::
    foreach (ts :: List STy) (args :: List STy) (s :: ExtSizeExpr) (fs :: List STy) (r :: STy) ->
    lenSTys args :~: arity ->
    NuFieldsOk sig d arity fs ->
    instSTyTypes Zero ts (conAltTy args s (MkSCon False fs) r)
        :~: conAltTy (instSTysTypes Zero ts args) s (MkSCon False fs) (instSTyTypes Zero ts r)
instTypesConAltNu ts args s fs r eqLen nfs =
    case instTypesFunTys Zero ts (instSTysParams Zero args s fs) r of
        Refl -> case instTypesInstNuFields Zero ts args s eqLen nfs of Refl -> Refl

-- | Helper: 'instSTyParams Zero' ignores @s@ on depth-0 'PosSTy'.
posZeroIgnoreS ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTy sig d Zero arity f ->
    instSTyParams Zero args s f :~: instSTyParams Zero args (EFin Size0) f
posZeroIgnoreS _ _ (PSTVar _) = Refl
posZeroIgnoreS _ _ PSTUnit = Refl
posZeroIgnoreS _ _ PSTBool = Refl
posZeroIgnoreS _ _ PSTNat = Refl
posZeroIgnoreS args s (PSTProd a b) = case posZeroIgnoreS args s a of
    Refl -> case posZeroIgnoreS args s b of Refl -> Refl
posZeroIgnoreS args s (PSTArr a b) = case posZeroNoArgs Zero args s a of
    Refl -> case posZeroNoArgs Zero args (EFin Size0) a of
        Refl -> case posZeroIgnoreS args s b of Refl -> Refl
posZeroIgnoreS args s (PSTList fs a) = case fs of
    FSZero -> case posZeroIgnoreS args s a of Refl -> Refl
    FSInfty -> case posZeroIgnoreS args s a of Refl -> Refl
    FSVar lt -> case notLtZero lt of {}
posZeroIgnoreS args s (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSVar lt -> case notLtZero lt of {}
posZeroIgnoreS args s (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posZeroIgnoreSList args s xs of Refl -> Refl
    FSVar lt -> case notLtZero lt of {}

-- | Pointwise 'posZeroIgnoreS'.
posZeroIgnoreSList ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d Zero arity fs ->
    instSTysParams Zero args s fs :~: instSTysParams Zero args (EFin Size0) fs
posZeroIgnoreSList _ _ PSTsNil = Refl
posZeroIgnoreSList args s (PSTsCons f fs) = case posZeroIgnoreS args s f of
    Refl -> case posZeroIgnoreSList args s fs of Refl -> Refl

-- | Helper: 'instSTyParams (Succ Zero)' ignores @s@ on depth-1 'PosSTy'.
posOneIgnoreS ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTy sig d (Succ Zero) arity f ->
    instSTyParams (Succ Zero) args s f :~: instSTyParams (Succ Zero) args (EFin Size0) f
posOneIgnoreS _ _ (PSTVar _) = Refl
posOneIgnoreS _ _ PSTUnit = Refl
posOneIgnoreS _ _ PSTBool = Refl
posOneIgnoreS _ _ PSTNat = Refl
posOneIgnoreS args s (PSTProd a b) = case posOneIgnoreS args s a of
    Refl -> case posOneIgnoreS args s b of Refl -> Refl
posOneIgnoreS args s (PSTArr a b) = case posZeroNoArgs (Succ Zero) args s a of
    Refl -> case posZeroNoArgs (Succ Zero) args (EFin Size0) a of
        Refl -> case posOneIgnoreS args s b of Refl -> Refl
posOneIgnoreS args s (PSTList fs a) = case fs of
    FSZero -> case posOneIgnoreS args s a of Refl -> Refl
    FSInfty -> case posOneIgnoreS args s a of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneIgnoreS args s a of Refl -> Refl
posOneIgnoreS args s (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneIgnoreSList args s xs of Refl -> Refl
posOneIgnoreS args s (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSInfty -> case posOneIgnoreSList args s xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneIgnoreSList args s xs of Refl -> Refl

-- | Pointwise 'posOneIgnoreS'.
posOneIgnoreSList ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    PosSTys sig d (Succ Zero) arity fs ->
    instSTysParams (Succ Zero) args s fs :~: instSTysParams (Succ Zero) args (EFin Size0) fs
posOneIgnoreSList _ _ PSTsNil = Refl
posOneIgnoreSList args s (PSTsCons f fs) = case posOneIgnoreS args s f of
    Refl -> case posOneIgnoreSList args s fs of Refl -> Refl

-- | Helper: 'instSTyParams (Succ Zero)' ignores outer @s@ on existential 'MuFieldOk'.
muFieldIgnoreS ::
    foreach (args :: List STy) (s :: ExtSizeExpr) ->
    lenSTys args :~: arity ->
    MuFieldOk sig d arity True f ->
    instSTyParams (Succ Zero) (shiftSTysSize Zero args) s f :~: SubstPayloadUnder1 args f
muFieldIgnoreS args s _ (MFBaseEx _ pf) = posOneIgnoreS (shiftSTysSize Zero args) s pf
muFieldIgnoreS args s eqLen MFSelf =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) s eqLen of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of Refl -> Refl
muFieldIgnoreS args s eqLen (MFListSelf fs pin) = case fs of
    FSZero -> case muFieldIgnoreS args s eqLen pin of Refl -> Refl
    FSInfty -> case muFieldIgnoreS args s eqLen pin of Refl -> Refl
    FSVar (LESucc LEZero) -> case muFieldIgnoreS args s eqLen pin of Refl -> Refl
muFieldIgnoreS args s eqLen (MFProd pa pb) = case muFieldIgnoreS args s eqLen pa of
    Refl -> case muFieldIgnoreS args s eqLen pb of Refl -> Refl
muFieldIgnoreS args s eqLen (MFArr pa pb) = case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) s pa of
    Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case muFieldIgnoreS args s eqLen pb of Refl -> Refl

-- | Helper: @substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f@ on 'PosSTy'.
posOneConAltEq ::
    foreach (args :: List STy) ->
    PosSTy sig d (Succ Zero) arity f ->
    substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f
posOneConAltEq args (PSTVar x) = goNth args x
  where
    goNth :: foreach (as :: List STy) -> LTNat v ar -> substSTySize Zero (SVar Zero) (nthSTy (shiftSTysSize Zero (shiftSTysSize Zero as)) v) :~: nthSTy (shiftSTysSize Zero as) v
    goNth [] _ = Refl
    goNth (a : _) (LESucc LEZero) = substShiftSTySize Zero (SVar Zero) (shiftSTySize Zero a)
    goNth (_ : as) (LESucc (LESucc lt)) = goNth as (LESucc lt)
posOneConAltEq _ PSTUnit = Refl
posOneConAltEq _ PSTBool = Refl
posOneConAltEq _ PSTNat = Refl
posOneConAltEq args (PSTProd a b) = case posOneConAltEq args a of
    Refl -> case posOneConAltEq args b of Refl -> Refl
posOneConAltEq args (PSTArr a b) =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) a of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) a of
            Refl -> case posZeroSubstSize Zero (SVar Zero) a of
                Refl -> case posOneConAltEq args b of Refl -> Refl
posOneConAltEq args (PSTList fs a) = case fs of
    FSZero -> case posOneConAltEq args a of Refl -> Refl
    FSInfty -> case posOneConAltEq args a of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneConAltEq args a of Refl -> Refl
posOneConAltEq args (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posOneConAltEqList args xs of Refl -> Refl
    FSInfty -> case posOneConAltEqList args xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneConAltEqList args xs of Refl -> Refl
posOneConAltEq args (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posOneConAltEqList args xs of Refl -> Refl
    FSInfty -> case posOneConAltEqList args xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneConAltEqList args xs of Refl -> Refl

-- | Pointwise 'posOneConAltEq'.
posOneConAltEqList ::
    foreach (args :: List STy) ->
    PosSTys sig d (Succ Zero) arity fs ->
    substSTysSize Zero (SVar Zero) (instSTysParams (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) fs)
        :~: instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) fs
posOneConAltEqList _ PSTsNil = Refl
posOneConAltEqList args (PSTsCons f fs) = case posOneConAltEq args f of
    Refl -> case posOneConAltEqList args fs of Refl -> Refl

-- | Helper: @substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f@ on 'MuFieldOk'.
muFieldConAltEq ::
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    MuFieldOk sig d arity True f ->
    substSTySize Zero (SVar Zero) (SubstPayloadUnder1 (shiftSTysSize Zero args) f) :~: SubstPayloadUnder1 args f
muFieldConAltEq args _ (MFBaseEx _ pf) = posOneConAltEq args pf
muFieldConAltEq args eqLen MFSelf =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> case lenShiftSTysSizeRaw Zero (shiftSTysSize Zero args) of
            Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) eqLen of
                Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of
                    Refl -> case substShiftSTysSize Zero (SVar Zero) (shiftSTysSize Zero args) of Refl -> Refl
muFieldConAltEq args eqLen (MFListSelf fs pin) = case fs of
    FSZero -> case muFieldConAltEq args eqLen pin of Refl -> Refl
    FSInfty -> case muFieldConAltEq args eqLen pin of Refl -> Refl
    FSVar (LESucc LEZero) -> case muFieldConAltEq args eqLen pin of Refl -> Refl
muFieldConAltEq args eqLen (MFProd pa pb) = case muFieldConAltEq args eqLen pa of
    Refl -> case muFieldConAltEq args eqLen pb of Refl -> Refl
muFieldConAltEq args eqLen (MFArr pa pb) =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero (shiftSTysSize Zero args)) (EFin Size0) pa of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
            Refl -> case posZeroSubstSize Zero (SVar Zero) pa of
                Refl -> case muFieldConAltEq args eqLen pb of Refl -> Refl

-- | Recover the retained left index @x@ from a strict order proof @LTNat x y@.
ltLeftNat :: LTNat x y -> Is x
ltLeftNat (LESucc LEZero) = Is Zero
ltLeftNat (LESucc lt@(LESucc _)) = case ltLeftNat lt of Is m -> Is (Succ m)

{- | Finite instantiation equation for depth-1 'PosSTy' in 'STNu':
@instSTyParams Zero args (EFin i) f :~: substSTySize Zero i (SubstPayloadUnder1 args f)@.
-}
posOneFinInstEq ::
    foreach (args :: List STy) (i :: SizeExpr) ->
    lenSTys args :~: arity ->
    PosSTy sig d (Succ Zero) arity f ->
    instSTyParams Zero args (EFin i) f :~: substSTySize Zero i (SubstPayloadUnder1 args f)
posOneFinInstEq args i eqLen (PSTVar lt) =
    case ltLeftNat lt of
        Is x -> case nthShiftSTysSize Zero args lt eqLen of
            Refl -> case substShiftSTySize Zero i (nthSTy args x) of Refl -> Refl
posOneFinInstEq _ _ _ PSTUnit = Refl
posOneFinInstEq _ _ _ PSTBool = Refl
posOneFinInstEq _ _ _ PSTNat = Refl
posOneFinInstEq args i eqLen (PSTProd a b) = case posOneFinInstEq args i eqLen a of
    Refl -> case posOneFinInstEq args i eqLen b of Refl -> Refl
posOneFinInstEq args i eqLen (PSTArr a b) =
    case posZeroNoArgs Zero args (EFin i) a of
        Refl -> case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) a of
            Refl -> case posZeroSubstSize Zero i a of
                Refl -> case posOneFinInstEq args i eqLen b of Refl -> Refl
posOneFinInstEq args i eqLen (PSTList fs a) = case fs of
    FSZero -> case posOneFinInstEq args i eqLen a of Refl -> Refl
    FSInfty -> case posOneFinInstEq args i eqLen a of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneFinInstEq args i eqLen a of Refl -> Refl
posOneFinInstEq args i eqLen (PSTMu _ _ fs _ xs) = case fs of
    FSZero -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSInfty -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
posOneFinInstEq args i eqLen (PSTNu _ _ fs _ xs) = case fs of
    FSZero -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSInfty -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl
    FSVar (LESucc LEZero) -> case posOneFinInstEqList args i eqLen xs of Refl -> Refl

-- | Pointwise 'posOneFinInstEq'.
posOneFinInstEqList ::
    foreach (args :: List STy) (i :: SizeExpr) ->
    lenSTys args :~: arity ->
    PosSTys sig d (Succ Zero) arity fs ->
    instSTysParams Zero args (EFin i) fs :~: substSTysSize Zero i (instSTysParams (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) fs)
posOneFinInstEqList _ _ _ PSTsNil = Refl
posOneFinInstEqList args i eqLen (PSTsCons f fs) = case posOneFinInstEq args i eqLen f of
    Refl -> case posOneFinInstEqList args i eqLen fs of Refl -> Refl

-- | Well-formedness of 'SubstPayloadUnder1 args f' for 'MuFieldOk'.
wfMuField ::
    foreach (args :: List STy) ->
    lenSTys args :~: arity ->
    WfSTys sig Zero args ->
    Lookup sig d (MkSDecl InductiveDecl arity cons) ->
    MuFieldOk sig d arity True f ->
    WfSTy sig Zero SL0 (SubstPayloadUnder1 args f)
wfMuField args eqLen was _ (MFBaseEx _ pf) =
    case lenShiftSTysSizeRaw Zero args of
        Refl -> wfInstPosSTy (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen (wfShiftSTysSize Zero was) pf
wfMuField args eqLen was ld MFSelf =
    case lenShiftSTysSizeWf Zero was of
        Refl -> case instParamVars (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) eqLen of
            Refl -> WfSTMu ld eqLen (wfShiftSTysSize Zero was)
wfMuField args eqLen was ld (MFListSelf _ pin) = WfSTList (wfMuField args eqLen was ld pin)
wfMuField args eqLen was ld (MFProd pa pb) = WfSTProd (wfMuField args eqLen was ld pa) (wfMuField args eqLen was ld pb)
wfMuField args eqLen was ld (MFArr pa pb) =
    case posZeroNoArgs (Succ Zero) (shiftSTysSize Zero args) (EFin Size0) pa of
        Refl -> case posZeroNoArgs Zero [] (EFin Size0) pa of
            Refl -> WfSTArr (wfInstPosSTy Zero [] (EFin Size0) Refl WfSTysNil pa) (wfMuField args eqLen was ld pb)

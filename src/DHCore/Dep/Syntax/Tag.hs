{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Static syntax constructor tags and their nominal equality proof.
module DHCore.Dep.Syntax.Tag (
    eqMatchFlag (..),
    eqRetVis (..),
    eqExistsFlag (..),
    eqTermMode (..),
    eqSizeSort (..),
    eqSizeOrdRel (..),
    eqTag (..),
    eqTags (..),
    SynTag (..),
    eqSynTag,
) where

import DHCore.Dep.Prim (eqPrimLit, eqPrimTy)
import DHCore.Dep.Prim.IntAdd (eqIntWidth)
import DHCore.Dep.Prim.Ops (eqPrimOp1, eqPrimOp2)
import DHCore.Dep.Prim.RuntimeRep (eqLevityVal, eqScalarRep, eqSortTyCon)
import DHCore.Dep.PrimCase (eqPrimKeys)
import DHCore.Dep.Syntax
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (eqNatMaybe)
import Data.Retained.Dependent (Is (Is))
import Data.Type.Equality ((:~:) (Refl))
import GHC.List (List)

{- Note [Generated syntax tag equality]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The SynTag declaration and the field comparator map in
scripts/generate-syntax-tag.py specify the generated equalities.
The generator preserves the left constructor dispatch and the order
of field comparisons. A path identifies an exact constructor in a
group that has the same field types. A comparison uses that path and
the field proofs to construct the nominal equality.

Run scripts/generate-syntax-tag.py with --check to verify the generated
section. Run it without options after changing the tag declaration or
the field comparator map.
-}

-- | Syntactic equality of retained binder visibility flags.
eqRetVis :: foreach (a :: RetVis) (b :: RetVis) -> Maybe (a :~: b)
eqRetVis Required Required = Just Refl
eqRetVis Specified Specified = Just Refl
eqRetVis Inferred Inferred = Just Refl
eqRetVis Dictionary Dictionary = Just Refl
eqRetVis _ _ = Nothing

-- | Syntactic equality of matchability flags.
eqMatchFlag :: foreach (a :: MatchFlag) (b :: MatchFlag) -> Maybe (a :~: b)
eqMatchFlag Matchable Matchable = Just Refl
eqMatchFlag Unmatchable Unmatchable = Just Refl
eqMatchFlag _ _ = Nothing

-- | Syntactic equality of existential flags.
eqExistsFlag :: foreach (a :: ExistsFlag) (b :: ExistsFlag) -> Maybe (a :~: b)
eqExistsFlag ExplicitExists ExplicitExists = Just Refl
eqExistsFlag ImplicitExists ImplicitExists = Just Refl
eqExistsFlag _ _ = Nothing

-- | Syntactic equality of termination modes.
eqTermMode :: foreach (a :: TermMode) (b :: TermMode) -> Maybe (a :~: b)
eqTermMode ModeP ModeP = Just Refl
eqTermMode ModeL ModeL = Just Refl
eqTermMode _ _ = Nothing

-- | Syntactic equality of size sorts.
eqSizeSort :: foreach (a :: SizeSort) (b :: SizeSort) -> Maybe (a :~: b)
eqSizeSort SortSize SortSize = Just Refl
eqSizeSort SortExtSize SortExtSize = Just Refl
eqSizeSort _ _ = Nothing

-- | Syntactic equality of size ordering relations.
eqSizeOrdRel :: foreach (a :: SizeOrdRel) (b :: SizeOrdRel) -> Maybe (a :~: b)
eqSizeOrdRel SizeLt SizeLt = Just Refl
eqSizeOrdRel SizeLe SizeLe = Just Refl
eqSizeOrdRel _ _ = Nothing

-- | Syntactic equality of slot tags.
eqTag :: foreach (a :: SlotTag) (b :: SlotTag) -> Maybe (a :~: b)
eqTag TagTy TagTy = Just Refl
eqTag TagTyK TagTyK = Just Refl
eqTag TagTyArr TagTyArr = Just Refl
eqTag TagCo TagCo = Just Refl
eqTag TagTm TagTm = Just Refl
eqTag TagPrim TagPrim = Just Refl
eqTag _ _ = Nothing

-- | Syntactic equality of slot tag lists.
eqTags :: foreach (a :: List SlotTag) (b :: List SlotTag) -> Maybe (a :~: b)
eqTags [] [] = Just Refl
eqTags (a : as) (b : bs) = case eqTag a b of
    Just Refl -> case eqTags as bs of
        Just Refl -> Just Refl
        Nothing -> Nothing
    Nothing -> Nothing
eqTags _ _ = Nothing

-- | Constructor tags with static payloads for "DHCore.Dep.Syntax".
data SynTag
    = SKTySort
    | SKTyVal
    | SKFun
    | SKCoFun
    | STSort
    | STTypeHead SortTyCon
    | STLevity
    | STLevVal LevityVal
    | STRuntimeRep
    | STRepBoxed
    | STRepScalar ScalarRep
    | STRepTuple
    | STRepSum
    | STStatePrim
    | STUnboxedTuple
    | STUnboxedSum
    | STMatchability
    | STMultiplicity
    | STMultOne
    | STMultMany
    | STMultMul
    | STSize
    | STExtSize
    | STSize0
    | STSizeUp
    | STSizeMax
    | STSizeFin
    | STSizeInfty
    | STSizeLt SizeSort
    | STSizeLe SizeSort
    | STSizeSub
    | STDelayed SizeSort
    | STSizeArr
    | STHidden
    | STArr TermMode
    | STAll TermMode
    | STExists ExistsFlag
    | STPi TermMode RetVis
    | STCoArr
    | STCoArrR
    | STCon Nat
    | STFam Nat
    | STPrim PrimTy
    | STSolo
    | STApp
    | STCast
    | STCApp
    | STPro Nat Nat
    | STTm
    | SCoRefl
    | SCoSym
    | SCoTrans
    | SCoCon Nat
    | SCoFamily Nat Nat
    | SCoFamilyCong Nat
    | SCoApp
    | SCoAppE
    | SCoCApp
    | SCoAppL
    | SCoAppR
    | SCoPro Nat Nat
    | SCoStep
    | SCoNth Nat
    | SCoCall
    | SCoFunExt Nat
    | SCoCase
    | SCoCaseR
    | SCoFieldR Nat Nat
    | SCoCoArrL
    | SCoCoArrR
    | SCoKindDom
    | SCoMultMul
    | SCoSelMult
    | SCoSelMultR
    | SCoSizeUp
    | SCoSizeUpDom
    | SCoSizeMax
    | SCoSizeFin
    | SCoSizeFinDom
    | SCoSizeLt SizeSort
    | SCoSizeLe SizeSort
    | SCoSizeOrdL
    | SCoSizeOrdR
    | SCoSizeSub
    | SCoSizeSubL
    | SCoSizeSubR
    | SCoDelayed SizeSort
    | SCoDelayedSize
    | SCoDelayedFn
    | SCoSizeArr
    | SCoSizeArrDom
    | SCoSizeArrCod
    | SCoArr TermMode
    | SCoAll TermMode
    | SCoAllD TermMode
    | SCoExists ExistsFlag
    | SCoPi TermMode RetVis RetVis
    | SCoPiD TermMode RetVis RetVis
    | SCoCoArr
    | SCoPiDom
    | SCoDom
    | SCoCod
    | SCoInst
    | SCoInstR
    | SCoCoInst
    | SCoGRefl
    | SCoGReflFun
    | SCoLam TermMode
    | SCoLamR TermMode RetVis RetVis
    | SCoTLam TermMode
    | SCoCoLam
    | SCoFix
    | SCoLet
    | SCoTypeHead SortTyCon
    | SCoTypeHeadRep
    | SCoRepBoxed
    | SCoRepBoxedLev
    | SCoRepTuple
    | SCoRepTupleNth Nat
    | SCoRepSum
    | SCoRepSumNth Nat
    | SCoStatePrim
    | SCoStatePrimDom
    | SCoUTuple
    | SCoUTupleRepNth Nat
    | SCoUTupleElemNth Nat
    | SCoUSum
    | SCoUSumRepNth Nat
    | SCoUSumElemNth Nat
    | SCoAbsurd
    | SKCoRefl
    | SKCoSym
    | SKCoTrans
    | SKCoTy
    | SKCoFunK
    | SKCoCoFun
    | SKCoAllDom
    | SKCoKind
    | SRCoRefl
    | SRCoReplay
    | SRCoPackPush
    | SRCoSym
    | SRCoTrans
    | SRCoSub
    | SRCoNew Nat
    | SRCoArr TermMode
    | SRCoAll TermMode
    | SRCoAllD TermMode
    | SRCoExists ExistsFlag
    | SRCoPi TermMode RetVis RetVis
    | SRCoPiD TermMode RetVis RetVis
    | SRCoCon Nat
    | SRCoApp
    | SRCoDom
    | SRCoSoloField
    | SRCoCod
    | SRCoInst
    | SRCoInstK
    | SRCoInstArr
    | SRCoFunDom
    | SRCoFunInst
    | SRCoPiDom
    | SRCoInstR
    | SRCoCoInst
    | SRCoRCoArrL
    | SRCoRCoArrR
    | SRCoRCoInst
    | SRCoField Nat Nat
    | SRCoSizeArr
    | SRCoSizeArrCod
    | SRCoUTuple
    | SRCoUTupleElem Nat
    | SRCoUSum
    | SRCoUSumElem Nat
    | SRANom
    | SRARep
    | SRAPhant
    | SRASizeOrd
    | SRASizeSub
    | SSMCoRefl
    | SSMCoOne TermMode
    | SSMCoArr TermMode
    | SSMCoAll TermMode
    | SSMCoPi TermMode RetVis
    | SSMCoTrans
    | SSOrdCast
    | SSOrdReflLe SizeSort
    | SSOrdZeroLe
    | SSOrdUpLt
    | SSOrdTransLe SizeSort
    | SSOrdTransLt SizeSort
    | SSOrdTransLtLe SizeSort
    | SSOrdTransLeLt SizeSort
    | SSOrdLtToLe
    | SSOrdUpMonoLe
    | SSOrdUpMonoLt
    | SSOrdLtUp
    | SSOrdUpLe
    | SSOrdMaxL
    | SSOrdMaxR
    | SSOrdMaxLubLe
    | SSOrdMaxLubLt SizeSort
    | SSOrdFinInf
    | SSOrdLeInf
    | SSOrdExtZeroLe
    | SSOrdFinMonoLe
    | SSOrdFinUnpackLe
    | SSOrdFinLt
    | SSOrdFinUnpackLt
    | SSOrdExtLtToLe
    | SSOrdExtUpLe
    | SSOrdExtLtToUpLe
    | SSOrdExtMaxLubLe
    | SSubCast
    | SSubRefl
    | SSubTrans
    | SSubFun TermMode
    | SSubDelay SizeSort
    | SSubCov SizeSort Nat
    | SSubContra SizeSort Nat
    | SCCSlotFresh
    | SCCSlotClose
    | SCCPlan
    | SCCTCon Nat
    | SCCTDelay
    | SCCTArr TermMode
    | SEMatch MatchFlag
    | SEMultOne
    | SEMultMany
    | SEMultMul
    | SESize0
    | SESizeUp
    | SESizeMax
    | SESizeFin
    | SESizeInfty
    | SELam TermMode
    | SELamR TermMode RetVis
    | SEIntAdd IntWidth
    | SEPrimOp1 IntWidth PrimOp1
    | SEPrimOp2 IntWidth PrimOp2
    | SEUTuple
    | SECaseUTuple
    | SEUSum Nat
    | SECaseUSum
    | SESolo
    | SECaseSolo
    | SEApp
    | SETLam TermMode
    | SETApp
    | SECoLam
    | SECoLamR
    | SEPack
    | SEUnpack
    | SEObservedCase
    | SEObservedField
    | SEPrivateField
    | SEUnpackNested
    | SEUnpackCase
    | SEUnpackPack
    | SECoApp
    | SECoAppR
    | SECast
    | SECastR
    | SESubMult
    | SESizeOrdLam
    | SESizeSubLam
    | SESizeOrdApp
    | SESizeSubApp
    | SEDelay SizeSort
    | SEForce
    | SECoerceSize
    | SECloseCo
    | SECon Nat Nat (List SlotTag)
    | SECaseLit (List PrimLit)
    | SECase
    | SECaseMatch
    | SECaseR
    | SELet
    | SEFix
    | SELit PrimLit
    | SETy
    | SEAbsurd

data SynTagTree = SynTagLeaf SynTag | SynTagFork SynTagTree SynTagTree

data SynTagPath labels t where
    SynTagHere :: SynTagPath (SynTagLeaf t) t
    SynTagLeft :: SynTagPath l t -> SynTagPath (SynTagFork l r) t
    SynTagRight :: SynTagPath r t -> SynTagPath (SynTagFork l r) t

sameSynTagRoute :: SynTagPath l a -> SynTagPath r b -> Bool
sameSynTagRoute SynTagHere b = case b of
    SynTagHere -> True
    SynTagLeft _ -> False
    SynTagRight _ -> False
sameSynTagRoute (SynTagLeft a) b = case b of
    SynTagHere -> False
    SynTagLeft inner -> sameSynTagRoute a inner
    SynTagRight _ -> False
sameSynTagRoute (SynTagRight a) b = case b of
    SynTagHere -> False
    SynTagLeft _ -> False
    SynTagRight inner -> sameSynTagRoute a inner

sameSynTagPath :: SynTagPath labels a -> SynTagPath labels b -> Maybe (a :~: b)
sameSynTagPath SynTagHere b = case b of
    SynTagHere -> Just Refl
sameSynTagPath (SynTagLeft a) b = case b of
    SynTagLeft inner -> sameSynTagPath a inner
    SynTagRight _ -> Nothing
sameSynTagPath (SynTagRight a) b = case b of
    SynTagLeft _ -> Nothing
    SynTagRight inner -> sameSynTagPath a inner

{- FOURMOLU_DISABLE -}
-- BEGIN GENERATED TAG EQUALITY
type SynTagsNullary = (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SKTySort)) (SynTagFork (SynTagLeaf (SKTyVal)) (SynTagLeaf (SKFun)))) (SynTagFork (SynTagLeaf (SKCoFun)) (SynTagFork (SynTagLeaf (STSort)) (SynTagLeaf (STLevity))))) (SynTagFork (SynTagFork (SynTagLeaf (STRuntimeRep)) (SynTagFork (SynTagLeaf (STRepBoxed)) (SynTagLeaf (STRepTuple)))) (SynTagFork (SynTagLeaf (STRepSum)) (SynTagFork (SynTagLeaf (STStatePrim)) (SynTagLeaf (STUnboxedTuple)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (STUnboxedSum)) (SynTagFork (SynTagLeaf (STMatchability)) (SynTagLeaf (STMultiplicity)))) (SynTagFork (SynTagLeaf (STMultOne)) (SynTagFork (SynTagLeaf (STMultMany)) (SynTagLeaf (STMultMul))))) (SynTagFork (SynTagFork (SynTagLeaf (STSize)) (SynTagFork (SynTagLeaf (STExtSize)) (SynTagLeaf (STSize0)))) (SynTagFork (SynTagFork (SynTagLeaf (STSizeUp)) (SynTagLeaf (STSizeMax))) (SynTagFork (SynTagLeaf (STSizeFin)) (SynTagLeaf (STSizeInfty))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (STSizeSub)) (SynTagFork (SynTagLeaf (STSizeArr)) (SynTagLeaf (STHidden)))) (SynTagFork (SynTagLeaf (STCoArr)) (SynTagFork (SynTagLeaf (STCoArrR)) (SynTagLeaf (STSolo))))) (SynTagFork (SynTagFork (SynTagLeaf (STApp)) (SynTagFork (SynTagLeaf (STCast)) (SynTagLeaf (STCApp)))) (SynTagFork (SynTagLeaf (STTm)) (SynTagFork (SynTagLeaf (SCoRefl)) (SynTagLeaf (SCoSym)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SCoTrans)) (SynTagFork (SynTagLeaf (SCoApp)) (SynTagLeaf (SCoAppE)))) (SynTagFork (SynTagLeaf (SCoCApp)) (SynTagFork (SynTagLeaf (SCoAppL)) (SynTagLeaf (SCoAppR))))) (SynTagFork (SynTagFork (SynTagLeaf (SCoStep)) (SynTagFork (SynTagLeaf (SCoCall)) (SynTagLeaf (SCoCase)))) (SynTagFork (SynTagFork (SynTagLeaf (SCoCaseR)) (SynTagLeaf (SCoCoArrL))) (SynTagFork (SynTagLeaf (SCoCoArrR)) (SynTagLeaf (SCoKindDom)))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SCoMultMul)) (SynTagFork (SynTagLeaf (SCoSelMult)) (SynTagLeaf (SCoSelMultR)))) (SynTagFork (SynTagLeaf (SCoSizeUp)) (SynTagFork (SynTagLeaf (SCoSizeUpDom)) (SynTagLeaf (SCoSizeMax))))) (SynTagFork (SynTagFork (SynTagLeaf (SCoSizeFin)) (SynTagFork (SynTagLeaf (SCoSizeFinDom)) (SynTagLeaf (SCoSizeOrdL)))) (SynTagFork (SynTagLeaf (SCoSizeOrdR)) (SynTagFork (SynTagLeaf (SCoSizeSub)) (SynTagLeaf (SCoSizeSubL)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SCoSizeSubR)) (SynTagFork (SynTagLeaf (SCoDelayedSize)) (SynTagLeaf (SCoDelayedFn)))) (SynTagFork (SynTagLeaf (SCoSizeArr)) (SynTagFork (SynTagLeaf (SCoSizeArrDom)) (SynTagLeaf (SCoSizeArrCod))))) (SynTagFork (SynTagFork (SynTagLeaf (SCoCoArr)) (SynTagFork (SynTagLeaf (SCoPiDom)) (SynTagLeaf (SCoDom)))) (SynTagFork (SynTagFork (SynTagLeaf (SCoCod)) (SynTagLeaf (SCoInst))) (SynTagFork (SynTagLeaf (SCoInstR)) (SynTagLeaf (SCoCoInst))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SCoGRefl)) (SynTagFork (SynTagLeaf (SCoGReflFun)) (SynTagLeaf (SCoCoLam)))) (SynTagFork (SynTagLeaf (SCoFix)) (SynTagFork (SynTagLeaf (SCoLet)) (SynTagLeaf (SCoTypeHeadRep))))) (SynTagFork (SynTagFork (SynTagLeaf (SCoRepBoxed)) (SynTagFork (SynTagLeaf (SCoRepBoxedLev)) (SynTagLeaf (SCoRepTuple)))) (SynTagFork (SynTagFork (SynTagLeaf (SCoRepSum)) (SynTagLeaf (SCoStatePrim))) (SynTagFork (SynTagLeaf (SCoStatePrimDom)) (SynTagLeaf (SCoUTuple)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SCoUSum)) (SynTagFork (SynTagLeaf (SCoAbsurd)) (SynTagLeaf (SKCoRefl)))) (SynTagFork (SynTagLeaf (SKCoSym)) (SynTagFork (SynTagLeaf (SKCoTrans)) (SynTagLeaf (SKCoTy))))) (SynTagFork (SynTagFork (SynTagLeaf (SKCoFunK)) (SynTagFork (SynTagLeaf (SKCoCoFun)) (SynTagLeaf (SKCoAllDom)))) (SynTagFork (SynTagFork (SynTagLeaf (SKCoKind)) (SynTagLeaf (SRCoRefl))) (SynTagFork (SynTagLeaf (SRCoReplay)) (SynTagLeaf (SRCoPackPush))))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SRCoSym)) (SynTagFork (SynTagLeaf (SRCoTrans)) (SynTagLeaf (SRCoSub)))) (SynTagFork (SynTagLeaf (SRCoApp)) (SynTagFork (SynTagLeaf (SRCoDom)) (SynTagLeaf (SRCoSoloField))))) (SynTagFork (SynTagFork (SynTagLeaf (SRCoCod)) (SynTagFork (SynTagLeaf (SRCoInst)) (SynTagLeaf (SRCoInstK)))) (SynTagFork (SynTagLeaf (SRCoInstArr)) (SynTagFork (SynTagLeaf (SRCoFunDom)) (SynTagLeaf (SRCoFunInst)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SRCoPiDom)) (SynTagFork (SynTagLeaf (SRCoInstR)) (SynTagLeaf (SRCoCoInst)))) (SynTagFork (SynTagLeaf (SRCoRCoArrL)) (SynTagFork (SynTagLeaf (SRCoRCoArrR)) (SynTagLeaf (SRCoRCoInst))))) (SynTagFork (SynTagFork (SynTagLeaf (SRCoSizeArr)) (SynTagFork (SynTagLeaf (SRCoSizeArrCod)) (SynTagLeaf (SRCoUTuple)))) (SynTagFork (SynTagFork (SynTagLeaf (SRCoUSum)) (SynTagLeaf (SRANom))) (SynTagFork (SynTagLeaf (SRARep)) (SynTagLeaf (SRAPhant))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SRASizeOrd)) (SynTagFork (SynTagLeaf (SRASizeSub)) (SynTagLeaf (SSMCoRefl)))) (SynTagFork (SynTagLeaf (SSMCoTrans)) (SynTagFork (SynTagLeaf (SSOrdCast)) (SynTagLeaf (SSOrdZeroLe))))) (SynTagFork (SynTagFork (SynTagLeaf (SSOrdUpLt)) (SynTagFork (SynTagLeaf (SSOrdLtToLe)) (SynTagLeaf (SSOrdUpMonoLe)))) (SynTagFork (SynTagFork (SynTagLeaf (SSOrdUpMonoLt)) (SynTagLeaf (SSOrdLtUp))) (SynTagFork (SynTagLeaf (SSOrdUpLe)) (SynTagLeaf (SSOrdMaxL)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SSOrdMaxR)) (SynTagFork (SynTagLeaf (SSOrdMaxLubLe)) (SynTagLeaf (SSOrdFinInf)))) (SynTagFork (SynTagLeaf (SSOrdLeInf)) (SynTagFork (SynTagLeaf (SSOrdExtZeroLe)) (SynTagLeaf (SSOrdFinMonoLe))))) (SynTagFork (SynTagFork (SynTagLeaf (SSOrdFinUnpackLe)) (SynTagFork (SynTagLeaf (SSOrdFinLt)) (SynTagLeaf (SSOrdFinUnpackLt)))) (SynTagFork (SynTagFork (SynTagLeaf (SSOrdExtLtToLe)) (SynTagLeaf (SSOrdExtUpLe))) (SynTagFork (SynTagLeaf (SSOrdExtLtToUpLe)) (SynTagLeaf (SSOrdExtMaxLubLe)))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SSubCast)) (SynTagFork (SynTagLeaf (SSubRefl)) (SynTagLeaf (SSubTrans)))) (SynTagFork (SynTagLeaf (SCCSlotFresh)) (SynTagFork (SynTagLeaf (SCCSlotClose)) (SynTagLeaf (SCCPlan))))) (SynTagFork (SynTagFork (SynTagLeaf (SCCTDelay)) (SynTagFork (SynTagLeaf (SEMultOne)) (SynTagLeaf (SEMultMany)))) (SynTagFork (SynTagLeaf (SEMultMul)) (SynTagFork (SynTagLeaf (SESize0)) (SynTagLeaf (SESizeUp)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SESizeMax)) (SynTagFork (SynTagLeaf (SESizeFin)) (SynTagLeaf (SESizeInfty)))) (SynTagFork (SynTagLeaf (SEUTuple)) (SynTagFork (SynTagLeaf (SECaseUTuple)) (SynTagLeaf (SECaseUSum))))) (SynTagFork (SynTagFork (SynTagLeaf (SESolo)) (SynTagFork (SynTagLeaf (SECaseSolo)) (SynTagLeaf (SEApp)))) (SynTagFork (SynTagFork (SynTagLeaf (SETApp)) (SynTagLeaf (SECoLam))) (SynTagFork (SynTagLeaf (SECoLamR)) (SynTagLeaf (SEPack))))))) (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SEUnpack)) (SynTagFork (SynTagLeaf (SEObservedCase)) (SynTagLeaf (SEObservedField)))) (SynTagFork (SynTagLeaf (SEPrivateField)) (SynTagFork (SynTagLeaf (SEUnpackNested)) (SynTagLeaf (SEUnpackCase))))) (SynTagFork (SynTagFork (SynTagLeaf (SEUnpackPack)) (SynTagFork (SynTagLeaf (SECoApp)) (SynTagLeaf (SECoAppR)))) (SynTagFork (SynTagFork (SynTagLeaf (SECast)) (SynTagLeaf (SECastR))) (SynTagFork (SynTagLeaf (SESubMult)) (SynTagLeaf (SESizeOrdLam)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SESizeSubLam)) (SynTagFork (SynTagLeaf (SESizeOrdApp)) (SynTagLeaf (SESizeSubApp)))) (SynTagFork (SynTagLeaf (SEForce)) (SynTagFork (SynTagLeaf (SECoerceSize)) (SynTagLeaf (SECloseCo))))) (SynTagFork (SynTagFork (SynTagLeaf (SECase)) (SynTagFork (SynTagLeaf (SECaseMatch)) (SynTagLeaf (SECaseR)))) (SynTagFork (SynTagFork (SynTagLeaf (SELet)) (SynTagLeaf (SEFix))) (SynTagFork (SynTagLeaf (SETy)) (SynTagLeaf (SEAbsurd))))))))))

type SynTagsExistsFlag p0 = (SynTagFork (SynTagLeaf (STExists p0)) (SynTagFork (SynTagLeaf (SCoExists p0)) (SynTagLeaf (SRCoExists p0))))

type SynTagsNat p0 = (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (STCon p0)) (SynTagLeaf (STFam p0))) (SynTagFork (SynTagLeaf (SCoCon p0)) (SynTagLeaf (SCoFamilyCong p0)))) (SynTagFork (SynTagFork (SynTagLeaf (SCoNth p0)) (SynTagLeaf (SCoFunExt p0))) (SynTagFork (SynTagLeaf (SCoRepTupleNth p0)) (SynTagFork (SynTagLeaf (SCoRepSumNth p0)) (SynTagLeaf (SCoUTupleRepNth p0)))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SCoUTupleElemNth p0)) (SynTagLeaf (SCoUSumRepNth p0))) (SynTagFork (SynTagLeaf (SCoUSumElemNth p0)) (SynTagLeaf (SRCoNew p0)))) (SynTagFork (SynTagFork (SynTagLeaf (SRCoCon p0)) (SynTagLeaf (SRCoUTupleElem p0))) (SynTagFork (SynTagLeaf (SRCoUSumElem p0)) (SynTagFork (SynTagLeaf (SCCTCon p0)) (SynTagLeaf (SEUSum p0)))))))

type SynTagsNatNat p0 p1 = (SynTagFork (SynTagFork (SynTagLeaf (STPro p0 p1)) (SynTagLeaf (SCoFamily p0 p1))) (SynTagFork (SynTagLeaf (SCoPro p0 p1)) (SynTagFork (SynTagLeaf (SCoFieldR p0 p1)) (SynTagLeaf (SRCoField p0 p1)))))

type SynTagsSizeSort p0 = (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (STSizeLt p0)) (SynTagFork (SynTagLeaf (STSizeLe p0)) (SynTagLeaf (STDelayed p0)))) (SynTagFork (SynTagFork (SynTagLeaf (SCoSizeLt p0)) (SynTagLeaf (SCoSizeLe p0))) (SynTagFork (SynTagLeaf (SCoDelayed p0)) (SynTagLeaf (SSOrdReflLe p0))))) (SynTagFork (SynTagFork (SynTagLeaf (SSOrdTransLe p0)) (SynTagFork (SynTagLeaf (SSOrdTransLt p0)) (SynTagLeaf (SSOrdTransLtLe p0)))) (SynTagFork (SynTagFork (SynTagLeaf (SSOrdTransLeLt p0)) (SynTagLeaf (SSOrdMaxLubLt p0))) (SynTagFork (SynTagLeaf (SSubDelay p0)) (SynTagLeaf (SEDelay p0))))))

type SynTagsSizeSortNat p0 p1 = (SynTagFork (SynTagLeaf (SSubCov p0 p1)) (SynTagLeaf (SSubContra p0 p1)))

type SynTagsSortTyCon p0 = (SynTagFork (SynTagLeaf (STTypeHead p0)) (SynTagLeaf (SCoTypeHead p0)))

type SynTagsTermMode p0 = (SynTagFork (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (STArr p0)) (SynTagLeaf (STAll p0))) (SynTagFork (SynTagLeaf (SCoArr p0)) (SynTagLeaf (SCoAll p0)))) (SynTagFork (SynTagFork (SynTagLeaf (SCoAllD p0)) (SynTagLeaf (SCoLam p0))) (SynTagFork (SynTagLeaf (SCoTLam p0)) (SynTagLeaf (SRCoArr p0))))) (SynTagFork (SynTagFork (SynTagFork (SynTagLeaf (SRCoAll p0)) (SynTagLeaf (SRCoAllD p0))) (SynTagFork (SynTagLeaf (SSMCoOne p0)) (SynTagLeaf (SSMCoArr p0)))) (SynTagFork (SynTagFork (SynTagLeaf (SSMCoAll p0)) (SynTagLeaf (SSubFun p0))) (SynTagFork (SynTagLeaf (SCCTArr p0)) (SynTagFork (SynTagLeaf (SELam p0)) (SynTagLeaf (SETLam p0)))))))

type SynTagsTermModeRetVis p0 p1 = (SynTagFork (SynTagLeaf (STPi p0 p1)) (SynTagFork (SynTagLeaf (SSMCoPi p0 p1)) (SynTagLeaf (SELamR p0 p1))))

type SynTagsTermModeRetVisRetVis p0 p1 p2 = (SynTagFork (SynTagFork (SynTagLeaf (SCoPi p0 p1 p2)) (SynTagLeaf (SCoPiD p0 p1 p2))) (SynTagFork (SynTagLeaf (SCoLamR p0 p1 p2)) (SynTagFork (SynTagLeaf (SRCoPi p0 p1 p2)) (SynTagLeaf (SRCoPiD p0 p1 p2)))))

data SynTagRightView t where
    SynTagViewNullary :: SynTagPath (SynTagsNullary) t -> SynTagRightView t
    SynTagViewListPrimLit :: Is p0 -> SynTagRightView (SECaseLit p0)
    SynTagViewExistsFlag :: Is p0 -> SynTagPath (SynTagsExistsFlag p0) t -> SynTagRightView t
    SynTagViewIntWidth :: Is p0 -> SynTagRightView (SEIntAdd p0)
    SynTagViewIntWidthPrimOp1 :: Is p0 -> Is p1 -> SynTagRightView (SEPrimOp1 p0 p1)
    SynTagViewIntWidthPrimOp2 :: Is p0 -> Is p1 -> SynTagRightView (SEPrimOp2 p0 p1)
    SynTagViewLevityVal :: Is p0 -> SynTagRightView (STLevVal p0)
    SynTagViewMatchFlag :: Is p0 -> SynTagRightView (SEMatch p0)
    SynTagViewNat :: Is p0 -> SynTagPath (SynTagsNat p0) t -> SynTagRightView t
    SynTagViewNatNat :: Is p0 -> Is p1 -> SynTagPath (SynTagsNatNat p0 p1) t -> SynTagRightView t
    SynTagViewNatNatListSlotTag :: Is p0 -> Is p1 -> Is p2 -> SynTagRightView (SECon p0 p1 p2)
    SynTagViewPrimLit :: Is p0 -> SynTagRightView (SELit p0)
    SynTagViewPrimTy :: Is p0 -> SynTagRightView (STPrim p0)
    SynTagViewScalarRep :: Is p0 -> SynTagRightView (STRepScalar p0)
    SynTagViewSizeSort :: Is p0 -> SynTagPath (SynTagsSizeSort p0) t -> SynTagRightView t
    SynTagViewSizeSortNat :: Is p0 -> Is p1 -> SynTagPath (SynTagsSizeSortNat p0 p1) t -> SynTagRightView t
    SynTagViewSortTyCon :: Is p0 -> SynTagPath (SynTagsSortTyCon p0) t -> SynTagRightView t
    SynTagViewTermMode :: Is p0 -> SynTagPath (SynTagsTermMode p0) t -> SynTagRightView t
    SynTagViewTermModeRetVis :: Is p0 -> Is p1 -> SynTagPath (SynTagsTermModeRetVis p0 p1) t -> SynTagRightView t
    SynTagViewTermModeRetVisRetVis :: Is p0 -> Is p1 -> Is p2 -> SynTagPath (SynTagsTermModeRetVisRetVis p0 p1 p2) t -> SynTagRightView t

viewSynTag :: foreach (t :: SynTag) -> SynTagRightView t
viewSynTag SKTySort = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SKTyVal = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SKFun = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SKCoFun = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag STSort = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STLevity = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STRuntimeRep = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag STRepBoxed = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STRepTuple = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STRepSum = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag STStatePrim = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STUnboxedTuple = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STUnboxedSum = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag STMatchability = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STMultiplicity = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STMultOne = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag STMultMany = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STMultMul = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STSize = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag STExtSize = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STSize0 = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STSizeUp = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag STSizeMax = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag STSizeFin = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STSizeInfty = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STSizeSub = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag STSizeArr = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STHidden = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STCoArr = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag STCoArrR = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STSolo = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STApp = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag STCast = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag STCApp = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag STTm = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCoRefl = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoSym = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoTrans = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoApp = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoAppE = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoCApp = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCoAppL = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoAppR = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoStep = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoCall = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoCase = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoCaseR = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoCoArrL = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SCoCoArrR = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoKindDom = SynTagViewNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoMultMul = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoSelMult = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoSelMultR = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoSizeUp = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCoSizeUpDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoSizeMax = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoSizeFin = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoSizeFinDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoSizeOrdL = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoSizeOrdR = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCoSizeSub = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoSizeSubL = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoSizeSubR = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoDelayedSize = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoDelayedFn = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoSizeArr = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCoSizeArrDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoSizeArrCod = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoCoArr = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoPiDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoCod = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoInst = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SCoInstR = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoCoInst = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoGRefl = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoGReflFun = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoCoLam = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoFix = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCoLet = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoTypeHeadRep = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoRepBoxed = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoRepBoxedLev = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoRepTuple = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoRepSum = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoStatePrim = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SCoStatePrimDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCoUTuple = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCoUSum = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SCoAbsurd = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SKCoRefl = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SKCoSym = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SKCoTrans = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SKCoTy = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SKCoFunK = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SKCoCoFun = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SKCoAllDom = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SKCoKind = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoRefl = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoReplay = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoPackPush = SynTagViewNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoSym = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoTrans = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoSub = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoApp = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoDom = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoSoloField = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoCod = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoInst = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoInstK = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoInstArr = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoFunDom = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoFunInst = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoPiDom = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoInstR = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoCoInst = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoRCoArrL = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoRCoArrR = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoRCoInst = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoSizeArr = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SRCoSizeArrCod = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRCoUTuple = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRCoUSum = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SRANom = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SRARep = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SRAPhant = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SRASizeOrd = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SRASizeSub = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSMCoRefl = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSMCoTrans = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SSOrdCast = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdZeroLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdUpLt = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SSOrdLtToLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdUpMonoLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdUpMonoLt = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdLtUp = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdUpLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdMaxL = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdMaxR = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SSOrdMaxLubLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdFinInf = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdLeInf = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SSOrdExtZeroLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdFinMonoLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdFinUnpackLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SSOrdFinLt = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdFinUnpackLt = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdExtLtToLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdExtUpLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SSOrdExtLtToUpLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSOrdExtMaxLubLe = SynTagViewNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SSubCast = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SSubRefl = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SSubTrans = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCCSlotFresh = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SCCSlotClose = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SCCPlan = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SCCTDelay = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SEMultOne = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SEMultMany = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SEMultMul = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SESize0 = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SESizeUp = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SESizeMax = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SESizeFin = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SESizeInfty = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SEUTuple = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SECaseUTuple = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SECaseUSum = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SESolo = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SECaseSolo = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SEApp = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SETApp = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SECoLam = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SECoLamR = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SEPack = SynTagViewNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SEUnpack = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SEObservedCase = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SEObservedField = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SEPrivateField = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SEUnpackNested = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SEUnpackCase = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SEUnpackPack = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SECoApp = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SECoAppR = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SECast = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SECastR = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SESubMult = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SESizeOrdLam = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SESizeSubLam = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SESizeOrdApp = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SESizeSubApp = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SEForce = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
viewSynTag SECoerceSize = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SECloseCo = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SECase = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
viewSynTag SECaseMatch = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SECaseR = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag SELet = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
viewSynTag SEFix = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
viewSynTag SETy = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
viewSynTag SEAbsurd = SynTagViewNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
viewSynTag (SECaseLit p0) = SynTagViewListPrimLit (Is p0)
viewSynTag (STExists p0) = SynTagViewExistsFlag (Is p0) (SynTagLeft (SynTagHere))
viewSynTag (SCoExists p0) = SynTagViewExistsFlag (Is p0) (SynTagRight (SynTagLeft (SynTagHere)))
viewSynTag (SRCoExists p0) = SynTagViewExistsFlag (Is p0) (SynTagRight (SynTagRight (SynTagHere)))
viewSynTag (SEIntAdd p0) = SynTagViewIntWidth (Is p0)
viewSynTag (SEPrimOp1 p0 p1) = SynTagViewIntWidthPrimOp1 (Is p0) (Is p1)
viewSynTag (SEPrimOp2 p0 p1) = SynTagViewIntWidthPrimOp2 (Is p0) (Is p1)
viewSynTag (STLevVal p0) = SynTagViewLevityVal (Is p0)
viewSynTag (SEMatch p0) = SynTagViewMatchFlag (Is p0)
viewSynTag (STCon p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (STFam p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCoCon p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SCoFamilyCong p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SCoNth p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SCoFunExt p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCoRepTupleNth p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SCoRepSumNth p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))
viewSynTag (SCoUTupleRepNth p0) = SynTagViewNat (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))))
viewSynTag (SCoUTupleElemNth p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SCoUSumRepNth p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCoUSumElemNth p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SRCoNew p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SRCoCon p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SRCoUTupleElem p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SRCoUSumElem p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SCCTCon p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))
viewSynTag (SEUSum p0) = SynTagViewNat (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))))
viewSynTag (STPro p0 p1) = SynTagViewNatNat (Is p0) (Is p1) (SynTagLeft (SynTagLeft (SynTagHere)))
viewSynTag (SCoFamily p0 p1) = SynTagViewNatNat (Is p0) (Is p1) (SynTagLeft (SynTagRight (SynTagHere)))
viewSynTag (SCoPro p0 p1) = SynTagViewNatNat (Is p0) (Is p1) (SynTagRight (SynTagLeft (SynTagHere)))
viewSynTag (SCoFieldR p0 p1) = SynTagViewNatNat (Is p0) (Is p1) (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))
viewSynTag (SRCoField p0 p1) = SynTagViewNatNat (Is p0) (Is p1) (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))
viewSynTag (SECon p0 p1 p2) = SynTagViewNatNatListSlotTag (Is p0) (Is p1) (Is p2)
viewSynTag (SELit p0) = SynTagViewPrimLit (Is p0)
viewSynTag (STPrim p0) = SynTagViewPrimTy (Is p0)
viewSynTag (STRepScalar p0) = SynTagViewScalarRep (Is p0)
viewSynTag (STSizeLt p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))
viewSynTag (STSizeLe p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (STDelayed p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SCoSizeLt p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SCoSizeLe p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCoDelayed p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SSOrdReflLe p0) = SynTagViewSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SSOrdTransLe p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))
viewSynTag (SSOrdTransLt p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SSOrdTransLtLe p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SSOrdTransLeLt p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SSOrdMaxLubLt p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SSubDelay p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SEDelay p0) = SynTagViewSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SSubCov p0 p1) = SynTagViewSizeSortNat (Is p0) (Is p1) (SynTagLeft (SynTagHere))
viewSynTag (SSubContra p0 p1) = SynTagViewSizeSortNat (Is p0) (Is p1) (SynTagRight (SynTagHere))
viewSynTag (STTypeHead p0) = SynTagViewSortTyCon (Is p0) (SynTagLeft (SynTagHere))
viewSynTag (SCoTypeHead p0) = SynTagViewSortTyCon (Is p0) (SynTagRight (SynTagHere))
viewSynTag (STArr p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (STAll p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCoArr p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SCoAll p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SCoAllD p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SCoLam p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCoTLam p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SRCoArr p0) = SynTagViewTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SRCoAll p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SRCoAllD p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SSMCoOne p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SSMCoArr p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
viewSynTag (SSMCoAll p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
viewSynTag (SSubFun p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
viewSynTag (SCCTArr p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
viewSynTag (SELam p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))
viewSynTag (SETLam p0) = SynTagViewTermMode (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))))
viewSynTag (STPi p0 p1) = SynTagViewTermModeRetVis (Is p0) (Is p1) (SynTagLeft (SynTagHere))
viewSynTag (SSMCoPi p0 p1) = SynTagViewTermModeRetVis (Is p0) (Is p1) (SynTagRight (SynTagLeft (SynTagHere)))
viewSynTag (SELamR p0 p1) = SynTagViewTermModeRetVis (Is p0) (Is p1) (SynTagRight (SynTagRight (SynTagHere)))
viewSynTag (SCoPi p0 p1 p2) = SynTagViewTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagLeft (SynTagLeft (SynTagHere)))
viewSynTag (SCoPiD p0 p1 p2) = SynTagViewTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagLeft (SynTagRight (SynTagHere)))
viewSynTag (SCoLamR p0 p1 p2) = SynTagViewTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagRight (SynTagLeft (SynTagHere)))
viewSynTag (SRCoPi p0 p1 p2) = SynTagViewTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))
viewSynTag (SRCoPiD p0 p1 p2) = SynTagViewTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))

{-# NOINLINE compareSynTagNullary #-}
compareSynTagNullary :: SynTagPath (SynTagsNullary) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagNullary path b = case viewSynTag b of
    SynTagViewNullary other ->
        sameSynTagPath path other
    _ -> Nothing

compareSynTagListPrimLit :: Is p0 -> foreach (b :: SynTag) -> Maybe ((SECaseLit p0) :~: b)
compareSynTagListPrimLit (Is p0) b = case viewSynTag b of
    SynTagViewListPrimLit (Is q0) ->
        case eqPrimKeys p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagExistsFlag :: Is p0 -> SynTagPath (SynTagsExistsFlag p0) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagExistsFlag (Is p0) path b = case viewSynTag b of
    SynTagViewExistsFlag (Is q0) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqExistsFlag p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        sameSynTagPath path other
    _ -> Nothing

compareSynTagIntWidth :: Is p0 -> foreach (b :: SynTag) -> Maybe ((SEIntAdd p0) :~: b)
compareSynTagIntWidth (Is p0) b = case viewSynTag b of
    SynTagViewIntWidth (Is q0) ->
        case eqIntWidth p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagIntWidthPrimOp1 :: Is p0 -> Is p1 -> foreach (b :: SynTag) -> Maybe ((SEPrimOp1 p0 p1) :~: b)
compareSynTagIntWidthPrimOp1 (Is p0) (Is p1) b = case viewSynTag b of
    SynTagViewIntWidthPrimOp1 (Is q0) (Is q1) ->
        case eqIntWidth p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                case eqPrimOp1 p1 q1 of
                    Nothing -> Nothing
                    Just Refl ->
                        Just Refl
    _ -> Nothing

compareSynTagIntWidthPrimOp2 :: Is p0 -> Is p1 -> foreach (b :: SynTag) -> Maybe ((SEPrimOp2 p0 p1) :~: b)
compareSynTagIntWidthPrimOp2 (Is p0) (Is p1) b = case viewSynTag b of
    SynTagViewIntWidthPrimOp2 (Is q0) (Is q1) ->
        case eqIntWidth p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                case eqPrimOp2 p1 q1 of
                    Nothing -> Nothing
                    Just Refl ->
                        Just Refl
    _ -> Nothing

compareSynTagLevityVal :: Is p0 -> foreach (b :: SynTag) -> Maybe ((STLevVal p0) :~: b)
compareSynTagLevityVal (Is p0) b = case viewSynTag b of
    SynTagViewLevityVal (Is q0) ->
        case eqLevityVal p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagMatchFlag :: Is p0 -> foreach (b :: SynTag) -> Maybe ((SEMatch p0) :~: b)
compareSynTagMatchFlag (Is p0) b = case viewSynTag b of
    SynTagViewMatchFlag (Is q0) ->
        case eqMatchFlag p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagNat :: Is p0 -> SynTagPath (SynTagsNat p0) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagNat (Is p0) path b = case viewSynTag b of
    SynTagViewNat (Is q0) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqNatMaybe p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        sameSynTagPath path other
    _ -> Nothing

compareSynTagNatNat :: Is p0 -> Is p1 -> SynTagPath (SynTagsNatNat p0 p1) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagNatNat (Is p0) (Is p1) path b = case viewSynTag b of
    SynTagViewNatNat (Is q0) (Is q1) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqNatMaybe p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        case eqNatMaybe p1 q1 of
                            Nothing -> Nothing
                            Just Refl ->
                                sameSynTagPath path other
    _ -> Nothing

compareSynTagNatNatListSlotTag :: Is p0 -> Is p1 -> Is p2 -> foreach (b :: SynTag) -> Maybe ((SECon p0 p1 p2) :~: b)
compareSynTagNatNatListSlotTag (Is p0) (Is p1) (Is p2) b = case viewSynTag b of
    SynTagViewNatNatListSlotTag (Is q0) (Is q1) (Is q2) ->
        case eqNatMaybe p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                case eqNatMaybe p1 q1 of
                    Nothing -> Nothing
                    Just Refl ->
                        case eqTags p2 q2 of
                            Nothing -> Nothing
                            Just Refl ->
                                Just Refl
    _ -> Nothing

compareSynTagPrimLit :: Is p0 -> foreach (b :: SynTag) -> Maybe ((SELit p0) :~: b)
compareSynTagPrimLit (Is p0) b = case viewSynTag b of
    SynTagViewPrimLit (Is q0) ->
        case eqPrimLit p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagPrimTy :: Is p0 -> foreach (b :: SynTag) -> Maybe ((STPrim p0) :~: b)
compareSynTagPrimTy (Is p0) b = case viewSynTag b of
    SynTagViewPrimTy (Is q0) ->
        case eqPrimTy p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagScalarRep :: Is p0 -> foreach (b :: SynTag) -> Maybe ((STRepScalar p0) :~: b)
compareSynTagScalarRep (Is p0) b = case viewSynTag b of
    SynTagViewScalarRep (Is q0) ->
        case eqScalarRep p0 q0 of
            Nothing -> Nothing
            Just Refl ->
                Just Refl
    _ -> Nothing

compareSynTagSizeSort :: Is p0 -> SynTagPath (SynTagsSizeSort p0) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagSizeSort (Is p0) path b = case viewSynTag b of
    SynTagViewSizeSort (Is q0) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqSizeSort p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        sameSynTagPath path other
    _ -> Nothing

compareSynTagSizeSortNat :: Is p0 -> Is p1 -> SynTagPath (SynTagsSizeSortNat p0 p1) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagSizeSortNat (Is p0) (Is p1) path b = case viewSynTag b of
    SynTagViewSizeSortNat (Is q0) (Is q1) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqSizeSort p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        case eqNatMaybe p1 q1 of
                            Nothing -> Nothing
                            Just Refl ->
                                sameSynTagPath path other
    _ -> Nothing

compareSynTagSortTyCon :: Is p0 -> SynTagPath (SynTagsSortTyCon p0) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagSortTyCon (Is p0) path b = case viewSynTag b of
    SynTagViewSortTyCon (Is q0) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqSortTyCon p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        sameSynTagPath path other
    _ -> Nothing

compareSynTagTermMode :: Is p0 -> SynTagPath (SynTagsTermMode p0) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagTermMode (Is p0) path b = case viewSynTag b of
    SynTagViewTermMode (Is q0) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqTermMode p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        sameSynTagPath path other
    _ -> Nothing

compareSynTagTermModeRetVis :: Is p0 -> Is p1 -> SynTagPath (SynTagsTermModeRetVis p0 p1) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagTermModeRetVis (Is p0) (Is p1) path b = case viewSynTag b of
    SynTagViewTermModeRetVis (Is q0) (Is q1) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqTermMode p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        case eqRetVis p1 q1 of
                            Nothing -> Nothing
                            Just Refl ->
                                sameSynTagPath path other
    _ -> Nothing

compareSynTagTermModeRetVisRetVis :: Is p0 -> Is p1 -> Is p2 -> SynTagPath (SynTagsTermModeRetVisRetVis p0 p1 p2) t -> foreach (b :: SynTag) -> Maybe (t :~: b)
compareSynTagTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) path b = case viewSynTag b of
    SynTagViewTermModeRetVisRetVis (Is q0) (Is q1) (Is q2) other ->
        case sameSynTagRoute path other of
            False -> Nothing
            True ->
                case eqTermMode p0 q0 of
                    Nothing -> Nothing
                    Just Refl ->
                        case eqRetVis p1 q1 of
                            Nothing -> Nothing
                            Just Refl ->
                                case eqRetVis p2 q2 of
                                    Nothing -> Nothing
                                    Just Refl ->
                                        sameSynTagPath path other
    _ -> Nothing

-- | Decide equality of syntax constructor tags.
eqSynTag :: foreach (a :: SynTag) (b :: SynTag) -> Maybe (a :~: b)
eqSynTag SKTySort = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SKTyVal = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SKFun = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SKCoFun = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag STSort = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STLevity = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STRuntimeRep = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag STRepBoxed = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STRepTuple = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STRepSum = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag STStatePrim = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STUnboxedTuple = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STUnboxedSum = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag STMatchability = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STMultiplicity = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STMultOne = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag STMultMany = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STMultMul = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STSize = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag STExtSize = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STSize0 = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STSizeUp = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag STSizeMax = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag STSizeFin = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STSizeInfty = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STSizeSub = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag STSizeArr = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STHidden = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STCoArr = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag STCoArrR = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STSolo = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STApp = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag STCast = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag STCApp = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag STTm = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCoRefl = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoSym = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoTrans = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoApp = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoAppE = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoCApp = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCoAppL = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoAppR = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoStep = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoCall = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoCase = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoCaseR = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoCoArrL = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SCoCoArrR = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoKindDom = compareSynTagNullary (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoMultMul = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoSelMult = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoSelMultR = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoSizeUp = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCoSizeUpDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoSizeMax = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoSizeFin = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoSizeFinDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoSizeOrdL = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoSizeOrdR = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCoSizeSub = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoSizeSubL = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoSizeSubR = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoDelayedSize = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoDelayedFn = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoSizeArr = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCoSizeArrDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoSizeArrCod = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoCoArr = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoPiDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoCod = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoInst = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SCoInstR = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoCoInst = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoGRefl = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoGReflFun = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoCoLam = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoFix = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCoLet = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoTypeHeadRep = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoRepBoxed = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoRepBoxedLev = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoRepTuple = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoRepSum = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoStatePrim = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SCoStatePrimDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCoUTuple = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCoUSum = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SCoAbsurd = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SKCoRefl = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SKCoSym = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SKCoTrans = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SKCoTy = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SKCoFunK = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SKCoCoFun = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SKCoAllDom = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SKCoKind = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoRefl = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoReplay = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoPackPush = compareSynTagNullary (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoSym = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoTrans = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoSub = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoApp = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoDom = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoSoloField = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoCod = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoInst = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoInstK = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoInstArr = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoFunDom = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoFunInst = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoPiDom = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoInstR = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoCoInst = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoRCoArrL = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoRCoArrR = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoRCoInst = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoSizeArr = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SRCoSizeArrCod = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRCoUTuple = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRCoUSum = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SRANom = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SRARep = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SRAPhant = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SRASizeOrd = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SRASizeSub = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSMCoRefl = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSMCoTrans = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SSOrdCast = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdZeroLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdUpLt = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SSOrdLtToLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdUpMonoLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdUpMonoLt = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdLtUp = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdUpLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdMaxL = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdMaxR = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SSOrdMaxLubLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdFinInf = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdLeInf = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SSOrdExtZeroLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdFinMonoLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdFinUnpackLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SSOrdFinLt = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdFinUnpackLt = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdExtLtToLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdExtUpLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SSOrdExtLtToUpLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSOrdExtMaxLubLe = compareSynTagNullary (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SSubCast = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SSubRefl = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SSubTrans = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCCSlotFresh = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SCCSlotClose = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SCCPlan = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SCCTDelay = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SEMultOne = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SEMultMany = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SEMultMul = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SESize0 = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SESizeUp = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SESizeMax = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SESizeFin = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SESizeInfty = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SEUTuple = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SECaseUTuple = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SECaseUSum = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SESolo = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SECaseSolo = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SEApp = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SETApp = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SECoLam = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SECoLamR = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SEPack = compareSynTagNullary (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SEUnpack = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SEObservedCase = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SEObservedField = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SEPrivateField = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SEUnpackNested = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SEUnpackCase = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SEUnpackPack = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SECoApp = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SECoAppR = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SECast = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SECastR = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SESubMult = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SESizeOrdLam = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SESizeSubLam = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SESizeOrdApp = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SESizeSubApp = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SEForce = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere))))))))
eqSynTag SECoerceSize = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SECloseCo = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SECase = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))))))
eqSynTag SECaseMatch = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SECaseR = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag SELet = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))))))
eqSynTag SEFix = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))))))
eqSynTag SETy = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))))))
eqSynTag SEAbsurd = compareSynTagNullary (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))))))
eqSynTag (SECaseLit p0) = compareSynTagListPrimLit (Is p0)
eqSynTag (STExists p0) = compareSynTagExistsFlag (Is p0) (SynTagLeft (SynTagHere))
eqSynTag (SCoExists p0) = compareSynTagExistsFlag (Is p0) (SynTagRight (SynTagLeft (SynTagHere)))
eqSynTag (SRCoExists p0) = compareSynTagExistsFlag (Is p0) (SynTagRight (SynTagRight (SynTagHere)))
eqSynTag (SEIntAdd p0) = compareSynTagIntWidth (Is p0)
eqSynTag (SEPrimOp1 p0 p1) = compareSynTagIntWidthPrimOp1 (Is p0) (Is p1)
eqSynTag (SEPrimOp2 p0 p1) = compareSynTagIntWidthPrimOp2 (Is p0) (Is p1)
eqSynTag (STLevVal p0) = compareSynTagLevityVal (Is p0)
eqSynTag (SEMatch p0) = compareSynTagMatchFlag (Is p0)
eqSynTag (STCon p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (STFam p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCoCon p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SCoFamilyCong p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SCoNth p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SCoFunExt p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCoRepTupleNth p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SCoRepSumNth p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))
eqSynTag (SCoUTupleRepNth p0) = compareSynTagNat (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))))
eqSynTag (SCoUTupleElemNth p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SCoUSumRepNth p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCoUSumElemNth p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SRCoNew p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SRCoCon p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SRCoUTupleElem p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SRCoUSumElem p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SCCTCon p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))
eqSynTag (SEUSum p0) = compareSynTagNat (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))))
eqSynTag (STPro p0 p1) = compareSynTagNatNat (Is p0) (Is p1) (SynTagLeft (SynTagLeft (SynTagHere)))
eqSynTag (SCoFamily p0 p1) = compareSynTagNatNat (Is p0) (Is p1) (SynTagLeft (SynTagRight (SynTagHere)))
eqSynTag (SCoPro p0 p1) = compareSynTagNatNat (Is p0) (Is p1) (SynTagRight (SynTagLeft (SynTagHere)))
eqSynTag (SCoFieldR p0 p1) = compareSynTagNatNat (Is p0) (Is p1) (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))
eqSynTag (SRCoField p0 p1) = compareSynTagNatNat (Is p0) (Is p1) (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))
eqSynTag (SECon p0 p1 p2) = compareSynTagNatNatListSlotTag (Is p0) (Is p1) (Is p2)
eqSynTag (SELit p0) = compareSynTagPrimLit (Is p0)
eqSynTag (STPrim p0) = compareSynTagPrimTy (Is p0)
eqSynTag (STRepScalar p0) = compareSynTagScalarRep (Is p0)
eqSynTag (STSizeLt p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere))))
eqSynTag (STSizeLe p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (STDelayed p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SCoSizeLt p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SCoSizeLe p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCoDelayed p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SSOrdReflLe p0) = compareSynTagSizeSort (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SSOrdTransLe p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere))))
eqSynTag (SSOrdTransLt p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SSOrdTransLtLe p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SSOrdTransLeLt p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SSOrdMaxLubLt p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SSubDelay p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SEDelay p0) = compareSynTagSizeSort (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SSubCov p0 p1) = compareSynTagSizeSortNat (Is p0) (Is p1) (SynTagLeft (SynTagHere))
eqSynTag (SSubContra p0 p1) = compareSynTagSizeSortNat (Is p0) (Is p1) (SynTagRight (SynTagHere))
eqSynTag (STTypeHead p0) = compareSynTagSortTyCon (Is p0) (SynTagLeft (SynTagHere))
eqSynTag (SCoTypeHead p0) = compareSynTagSortTyCon (Is p0) (SynTagRight (SynTagHere))
eqSynTag (STArr p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (STAll p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCoArr p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SCoAll p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SCoAllD p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SCoLam p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCoTLam p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SRCoArr p0) = compareSynTagTermMode (Is p0) (SynTagLeft (SynTagRight (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SRCoAll p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SRCoAllD p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SSMCoOne p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SSMCoArr p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagLeft (SynTagRight (SynTagRight (SynTagHere)))))
eqSynTag (SSMCoAll p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagLeft (SynTagHere)))))
eqSynTag (SSubFun p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagRight (SynTagLeft (SynTagRight (SynTagHere)))))
eqSynTag (SCCTArr p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere)))))
eqSynTag (SELam p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))))
eqSynTag (SETLam p0) = compareSynTagTermMode (Is p0) (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))))
eqSynTag (STPi p0 p1) = compareSynTagTermModeRetVis (Is p0) (Is p1) (SynTagLeft (SynTagHere))
eqSynTag (SSMCoPi p0 p1) = compareSynTagTermModeRetVis (Is p0) (Is p1) (SynTagRight (SynTagLeft (SynTagHere)))
eqSynTag (SELamR p0 p1) = compareSynTagTermModeRetVis (Is p0) (Is p1) (SynTagRight (SynTagRight (SynTagHere)))
eqSynTag (SCoPi p0 p1 p2) = compareSynTagTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagLeft (SynTagLeft (SynTagHere)))
eqSynTag (SCoPiD p0 p1 p2) = compareSynTagTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagLeft (SynTagRight (SynTagHere)))
eqSynTag (SCoLamR p0 p1 p2) = compareSynTagTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagRight (SynTagLeft (SynTagHere)))
eqSynTag (SRCoPi p0 p1 p2) = compareSynTagTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagRight (SynTagRight (SynTagLeft (SynTagHere))))
eqSynTag (SRCoPiD p0 p1 p2) = compareSynTagTermModeRetVisRetVis (Is p0) (Is p1) (Is p2) (SynTagRight (SynTagRight (SynTagRight (SynTagHere))))
-- END GENERATED TAG EQUALITY
{- FOURMOLU_ENABLE -}

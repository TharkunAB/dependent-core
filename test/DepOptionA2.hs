{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Runtime verification for unified representation-indexed kinds ('TTypeHead',
'TRuntimeRep', 'TLevity', 'TStatePrim'), unboxed tuples and sums, concrete
representation checks on lambdas, liftedness enforcement on 'ELamR'/'ELet'/'EFix',
levity-polymorphic 'KCoKind', and all 172 total machine primitive operations.
-}
module DepOptionA2 (optionA2Tests) where

import DHCore.Dep.Check (Checked (..), RCoChecked (..), checkClosed, checkRCoClosed, wfSig)
import DHCore.Dep.EraseThm (eraseTerm, evalRTerm)
import DHCore.Dep.Force (derivSize, rcoSize, wfSigSize)
import DHCore.Dep.Prim (Binary (..), PrimLit (..), PrimTy (..), Signed (..))
import DHCore.Dep.Prim.Internal (Bits32 (..), Bits64 (..), CodePoint (..))
import DHCore.Dep.Prim.Ops (
    ArithOp (..),
    BitOp (..),
    BitWidth (..),
    CmpOp (..),
    PrimOp1 (..),
    PrimOp2 (..),
    evalPrimOp1Lit,
    evalPrimOp2Lit,
    primOp1ArgTy,
    primOp1ResTy,
    primOp2Arg1Ty,
    primOp2Arg2Ty,
    primOp2ResTy,
 )
import DHCore.Dep.Run (EvalResult (..), eval)
import DHCore.Dep.Syntax
import DHCore.Dep.Typing (Con (..), Decl (..), Sig, Slot (..))
import Data.Nat.Dependent (Nat (..))

n0, n1, n2, n3, n4 :: Nat
n0 = Zero
n1 = Succ n0
n2 = Succ n1
n3 = Succ n2
n4 = Succ n3

-- | Small signature: Bool (0), newtype WrapBool = MkWrapBool Bool (1).
sigA2 :: Sig
sigA2 =
    [ MkDecl [] [MkCon [], MkCon []]
    , MkNewDecl [] (TCon n0)
    ]

boolTy, wrapBoolTy :: Ty
boolTy = TCon n0
wrapBoolTy = TCon n1

falseE, trueE :: Expr
falseE = ECon n0 n0 [] [] [] [] []
trueE = ECon n0 n1 [] [] [] [] []

intRepTy, wordRepTy, zeroBitRepTy :: Ty
intRepTy = TRepScalar SIntRep
wordRepTy = TRepScalar SWordRep
zeroBitRepTy = TRepTuple []

intHeadTy, wordHeadTy, zeroBitHeadTy :: Ty
intHeadTy = TTypeHead SortType intRepTy
wordHeadTy = TTypeHead SortType wordRepTy
zeroBitHeadTy = TTypeHead SortType zeroBitRepTy

-- | Sample literal of every primitive type for exhaustive primop checks.
sampleLit :: PrimTy -> PrimLit
sampleLit PInt = LInt (Nonnegative (B1 (B2 BZero)))
sampleLit PChar = LChar (CodePoint (B1 (B2 (B1 (B1 (B1 (B1 BZero)))))))
sampleLit PWord = LWord (B2 (B1 BZero))
sampleLit PFloat = LFloat (Bits32 (B1 BZero))
sampleLit PDouble = LDouble (Bits64 (B2 BZero))
sampleLit PByteArray = LBigNat (B1 BZero)
sampleLit PUnit = LUnit
sampleLit PAddr = LAddr (B2 (B2 BZero))
sampleLit PInt8 = LInt8 (Nonnegative (B1 BZero))
sampleLit PInt16 = LInt16 (Negative (B2 BZero))
sampleLit PInt32 = LInt32 (Nonnegative (B2 (B1 BZero)))
sampleLit PInt64 = LInt64 (Negative (B1 (B1 BZero)))
sampleLit PWord8 = LWord8 (B2 BZero)
sampleLit PWord16 = LWord16 (B1 (B2 BZero))
sampleLit PWord32 = LWord32 (B2 (B2 BZero))
sampleLit PWord64 = LWord64 (B1 (B1 (B1 BZero)))

-- | Second sample literal distinct from 'sampleLit' for binary primop checks.
sampleLit2 :: PrimTy -> PrimLit
sampleLit2 PInt = LInt (Negative (B1 BZero))
sampleLit2 PChar = LChar (CodePoint (B2 (B2 (B1 (B1 (B1 (B1 BZero)))))))
sampleLit2 PWord = LWord (B1 (B2 BZero))
sampleLit2 PFloat = LFloat (Bits32 (B2 BZero))
sampleLit2 PDouble = LDouble (Bits64 (B1 BZero))
sampleLit2 PByteArray = LBigNat (B2 BZero)
sampleLit2 PUnit = LUnit
sampleLit2 PAddr = LAddr (B1 (B1 BZero))
sampleLit2 PInt8 = LInt8 (Negative (B2 BZero))
sampleLit2 PInt16 = LInt16 (Nonnegative (B1 BZero))
sampleLit2 PInt32 = LInt32 (Negative (B1 BZero))
sampleLit2 PInt64 = LInt64 (Nonnegative (B2 BZero))
sampleLit2 PWord8 = LWord8 (B1 BZero)
sampleLit2 PWord16 = LWord16 (B2 BZero)
sampleLit2 PWord32 = LWord32 (B1 BZero)
sampleLit2 PWord64 = LWord64 (B2 BZero)

allWidths :: [BitWidth]
allWidths = [W8, W16, W32, W64]

allArith :: [ArithOp]
allArith = [ArithAdd, ArithSub, ArithMul]

allBit :: [BitOp]
allBit = [BitAnd, BitOr, BitXor]

allCmp :: [CmpOp]
allCmp = [CmpEq, CmpNe, CmpLt, CmpLe, CmpGt, CmpGe]

-- | All 41 total unary primitive operations.
allPrimOp1 :: [PrimOp1]
allPrimOp1 =
    [ OpIntNeg
    , OpWordNot
    , OpInt2Word
    , OpWord2Int
    , OpOrd
    ]
        ++ [OpIntSNeg w | w <- allWidths]
        ++ [OpIntToIntS w | w <- allWidths]
        ++ [OpIntSToInt w | w <- allWidths]
        ++ [OpIntSToWordS w | w <- allWidths]
        ++ [OpWordSNot w | w <- allWidths]
        ++ [OpWordToWordS w | w <- allWidths]
        ++ [OpWordSToWord w | w <- allWidths]
        ++ [OpWordSToIntS w | w <- allWidths]
        ++ [ OpFloatToWord32
           , OpWord32ToFloat
           , OpDoubleToWord64
           , OpWord64ToDouble
           ]

-- | All 131 total binary primitive operations.
allPrimOp2 :: [PrimOp2]
allPrimOp2 =
    [OpIntArith o | o <- allArith]
        ++ [OpIntCmp o | o <- allCmp]
        ++ [OpWordArith o | o <- allArith]
        ++ [OpWordBit o | o <- allBit]
        ++ [OpWordCmp o | o <- allCmp]
        ++ [OpIntSArith w o | w <- allWidths, o <- allArith]
        ++ [OpIntSCmp w o | w <- allWidths, o <- allCmp]
        ++ [OpWordSArith w o | w <- allWidths, o <- allArith]
        ++ [OpWordSBit w o | w <- allWidths, o <- allBit]
        ++ [OpWordSCmp w o | w <- allWidths, o <- allCmp]
        ++ [OpCharCmp o | o <- allCmp]
        ++ [OpAddrPlus, OpAddrMinus]
        ++ [OpAddrCmp o | o <- allCmp]
        ++ [OpFloatCmp o | o <- allCmp]
        ++ [OpDoubleCmp o | o <- allCmp]

-- | Check a closed expression, force its derivation, and verify its inferred type.
acceptsAt :: Sig -> Expr -> Ty -> Bool
acceptsAt sig e expected = case checkClosed sig e of
    Just (Checked ws actual d) -> wfSigSize ws > 0 && derivSize d > 0 && actual == expected
    Nothing -> False

-- | Check that a closed expression is rejected by the kernel.
rejectsClosed :: Sig -> Expr -> Bool
rejectsClosed sig e = case wfSig sig of
    Just ws ->
        wfSigSize ws > 0 && case checkClosed sig e of
            Nothing -> True
            Just _ -> False
    Nothing -> False

-- | Check, evaluate, and verify erasure agreement against an expected value.
evalsTo :: Sig -> Expr -> Ty -> Expr -> Bool
evalsTo sig e expectedTy expectedVal = case checkClosed sig e of
    Just (Checked ws actual d) ->
        wfSigSize ws > 0
            && derivSize d > 0
            && actual == expectedTy
            && case eval sig ws (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) e d of
                Evaluated v _ _ dv ->
                    derivSize dv > 0
                        && v == expectedVal
                        && evalRTerm (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))) (eraseTerm e) == Just (eraseTerm expectedVal)
                _ -> False
    Nothing -> False

-- | Verify all 172 total primops through kernel typing, evaluation, and erasure.
checkAll172PrimOps :: IntWidth -> Bool
checkAll172PrimOps iw =
    length allPrimOp1 == 41
        && length allPrimOp2 == 131
        && all check1 allPrimOp1
        && all check2 allPrimOp2
  where
    check1 op =
        let argLit = sampleLit (primOp1ArgTy op)
            resTy = TPrim (primOp1ResTy op)
            e = EPrimOp1 iw op (ELit argLit)
         in case evalPrimOp1Lit iw op argLit of
                Nothing -> False
                Just expected -> evalsTo [] e resTy (ELit expected)
    check2 op =
        let arg1Lit = sampleLit (primOp2Arg1Ty op)
            arg2Lit = sampleLit2 (primOp2Arg2Ty op)
            resTy = TPrim (primOp2ResTy op)
            e = EPrimOp2 iw op (ELit arg1Lit) (ELit arg2Lit)
         in case evalPrimOp2Lit iw op arg1Lit arg2Lit of
                Nothing -> False
                Just expected -> evalsTo [] e resTy (ELit expected)

-- | Verify wrong-type primop applications fail closed.
checkPrimOpNegatives :: Bool
checkPrimOpNegatives =
    rejectsClosed [] (EPrimOp1 Int64Bits OpIntNeg (ELit (LWord BZero)))
        && rejectsClosed [] (EPrimOp1 Int64Bits OpOrd (ELit (LInt (Nonnegative BZero))))
        && rejectsClosed [] (EPrimOp1 Int64Bits OpFloatToWord32 (ELit (LDouble (Bits64 BZero))))
        && rejectsClosed [] (EPrimOp2 Int64Bits (OpIntArith ArithAdd) (ELit (LInt (Nonnegative BZero))) (ELit (LWord BZero)))
        && rejectsClosed [] (EPrimOp2 Int64Bits OpAddrPlus (ELit (LAddr BZero)) (ELit (LAddr BZero)))
        && rejectsClosed [] (EPrimOp2 Int64Bits (OpIntSArith W8 ArithAdd) (ELit (LInt8 (Nonnegative BZero))) (ELit (LInt16 (Nonnegative BZero))))

-- | Verify unboxed tuples (arity 0, 1, 2, 3), evaluation, and representational casts.
checkUnboxedTuples :: Bool
checkUnboxedTuples =
    let
        -- Arity 0: (# #)
        t0 = EUTuple [] [] []
        e0 = ECaseUTuple t0 boolTy trueE
        ok0 = evalsTo sigA2 e0 boolTy trueE
        -- Arity 1: (# Int# #)
        lit7 = ELit (LInt (Nonnegative (B1 (B1 (B1 BZero)))))
        t1 = EUTuple [intRepTy] [TPrim PInt] [lit7]
        arm1 = ELam ModeP TMultMany (TPrim PInt) (EPrimOp1 Int64Bits OpIntNeg (EVar n0))
        e1 = ECaseUTuple t1 (TPrim PInt) arm1
        ok1 = case evalPrimOp1Lit Int64Bits OpIntNeg (LInt (Nonnegative (B1 (B1 (B1 BZero))))) of
            Nothing -> False
            Just expected -> evalsTo sigA2 e1 (TPrim PInt) (ELit expected)
        -- Arity 2: (# Int#, Bool #)
        t2 = EUTuple [intRepTy, liftedRepTy] [TPrim PInt, boolTy] [lit7, trueE]
        arm2 = ELam ModeP TMultMany (TPrim PInt) (ELam ModeP TMultMany boolTy (EVar n0))
        e2 = ECaseUTuple t2 boolTy arm2
        ok2 = evalsTo sigA2 e2 boolTy trueE
        -- Arity 3: (# Int#, Bool, Word8# #) with newtype cast on middle element
        litW8 = ELit (LWord8 (B2 BZero))
        t3 = EUTuple [intRepTy, liftedRepTy, TRepScalar SWord8Rep] [TPrim PInt, wrapBoolTy, TPrim PWord8] [lit7, ECastR falseE (RCoSym (RCoNew n1 [])), litW8]
        rco3 = RCoUTuple [intRepTy, liftedRepTy, TRepScalar SWord8Rep] [RCoRefl (TPrim PInt), RCoNew n1 [], RCoRefl (TPrim PWord8)]
        arm3 = ELam ModeP TMultMany (TPrim PInt) (ELam ModeP TMultMany boolTy (ELam ModeP TMultMany (TPrim PWord8) (EVar n1)))
        e3 = ECaseUTuple (ECastR t3 rco3) boolTy arm3
        ok3 = evalsTo sigA2 e3 boolTy falseE
        -- Negative controls: mismatched lengths, wrong element type
        neg1 = rejectsClosed sigA2 (EUTuple [intRepTy] [TPrim PInt, boolTy] [lit7, trueE])
        neg2 = rejectsClosed sigA2 (EUTuple [intRepTy] [TPrim PInt] [trueE])
        neg3 = rejectsClosed sigA2 (ECaseUTuple t2 boolTy (ELam ModeP TMultMany boolTy (EVar n0)))
     in
        ok0 && ok1 && ok2 && ok3 && neg1 && neg2 && neg3

-- | Verify unboxed sums (arity 2 and 3), evaluation across every arm, and representational casts.
checkUnboxedSums :: Bool
checkUnboxedSums =
    let lit3 = ELit (LInt (Nonnegative (B1 (B1 BZero))))
        litW = ELit (LWord (B2 BZero))
        rs2 = [intRepTy, liftedRepTy]
        as2 = [TPrim PInt, boolTy]
        arms2 =
            [ ELam ModeP TMultMany (TPrim PInt) trueE
            , ELam ModeP TMultMany boolTy (EVar n0)
            ]
        ok2a = evalsTo sigA2 (ECaseUSum (EUSum rs2 as2 n0 lit3) boolTy arms2) boolTy trueE
        ok2b = evalsTo sigA2 (ECaseUSum (EUSum rs2 as2 n1 falseE) boolTy arms2) boolTy falseE
        -- Arity 3 with newtype representational cast on arm 1
        rs3 = [intRepTy, liftedRepTy, wordRepTy]
        as3Wrap = [TPrim PInt, wrapBoolTy, TPrim PWord]
        rco3 = RCoUSum rs3 [RCoRefl (TPrim PInt), RCoNew n1 [], RCoRefl (TPrim PWord)]
        arms3 =
            [ ELam ModeP TMultMany (TPrim PInt) falseE
            , ELam ModeP TMultMany boolTy (EVar n0)
            , ELam ModeP TMultMany (TPrim PWord) falseE
            ]
        s3 = ECastR (EUSum rs3 as3Wrap n1 (ECastR trueE (RCoSym (RCoNew n1 [])))) rco3
        ok3 = evalsTo sigA2 (ECaseUSum s3 boolTy arms3) boolTy trueE
        ok3c = evalsTo sigA2 (ECaseUSum (EUSum rs3 [TPrim PInt, boolTy, TPrim PWord] n2 litW) boolTy arms3) boolTy falseE
        -- Negative controls: out-of-range index, wrong arm count, mismatched payload type
        neg1 = rejectsClosed sigA2 (EUSum rs2 as2 n2 lit3)
        neg2 = rejectsClosed sigA2 (ECaseUSum (EUSum rs2 as2 n0 lit3) boolTy [ELam ModeP TMultMany (TPrim PInt) trueE])
        neg3 = rejectsClosed sigA2 (EUSum rs2 as2 n0 trueE)
     in ok2a && ok2b && ok3 && ok3c && neg1 && neg2 && neg3

-- | Verify concrete-rep ELam acceptance and rep-polymorphic / unboxed binder rejections.
checkRepAndLiftednessRules :: Bool
checkRepAndLiftednessRules =
    let
        -- Positive: concrete unboxed representations accepted on ELam
        lamInt = ELam ModeP TMultMany (TPrim PInt) (EVar n0)
        okInt = acceptsAt sigA2 lamInt (TArr ModeP unmatchableTy TMultMany intHeadTy intHeadTy (TPrim PInt) (TPrim PInt))
        lamUnit = ELam ModeP TMultMany (TPrim PUnit) (EVar n0)
        okUnit = acceptsAt sigA2 lamUnit (TArr ModeP unmatchableTy TMultMany zeroBitHeadTy zeroBitHeadTy (TPrim PUnit) (TPrim PUnit))
        lamState =
            ETLam
                ModeP
                kType
                (ELam ModeP TMultMany (TStatePrim (TVar n0)) (EVar n0))
        okState =
            acceptsAt
                sigA2
                lamState
                ( TAll
                    ModeP
                    unmatchableTy
                    kType
                    (TArr ModeP unmatchableTy TMultMany zeroBitHeadTy zeroBitHeadTy (TStatePrim (TVar n0)) (TStatePrim (TVar n0)))
                )
        lamUTuple =
            ELam
                ModeP
                TMultMany
                (TUnboxedTuple [intRepTy, liftedRepTy] [TPrim PInt, boolTy])
                (EVar n0)
        tuHead = TTypeHead SortType (TRepTuple [intRepTy, liftedRepTy])
        okUTuple =
            acceptsAt
                sigA2
                lamUTuple
                (TArr ModeP unmatchableTy TMultMany tuHead tuHead (TUnboxedTuple [intRepTy, liftedRepTy] [TPrim PInt, boolTy]) (TUnboxedTuple [intRepTy, liftedRepTy] [TPrim PInt, boolTy]))
        -- Negative: representation-polymorphic binder on ELam rejected
        badRepPolyLam =
            ETLam
                ModeP
                (kVal TRuntimeRep)
                ( ETLam
                    ModeP
                    (kTypeRep (TVar n0))
                    (ELam ModeP TMultMany (TVar n0) (EVar n0))
                )
        -- Negative: unboxed retained lambda (ELamR) rejected
        badRetInt = ELamR ModeP Required TMultMany (TPrim PInt) (EVar n0)
        badRetUnit = ELamR ModeP Required TMultMany (TPrim PUnit) (EVar n0)
        -- Negative: unboxed let (ELet) rejected
        badLetInt = ELet TMultMany (TPrim PInt) (ELit (LInt (Nonnegative BZero))) (EVar n0)
        badLetUnit = ELet TMultMany (TPrim PUnit) (ELit LUnit) (EVar n0)
        -- Negative: unboxed fix (EFix) rejected
        badFixInt = EFix (TPrim PInt) (EVar n0)
        badFixUTuple = EFix (TUnboxedTuple [] []) (EVar n0)
     in
        okInt
            && okUnit
            && okState
            && okUTuple
            && rejectsClosed sigA2 badRepPolyLam
            && rejectsClosed sigA2 badRetInt
            && rejectsClosed sigA2 badRetUnit
            && rejectsClosed sigA2 badLetInt
            && rejectsClosed sigA2 badLetUnit
            && rejectsClosed sigA2 badFixInt
            && rejectsClosed sigA2 badFixUTuple

-- | Verify levity-polymorphic heterogeneous KCoKind and Option A2 coercion formers.
checkKCoKindAndOptionA2Coercions :: Bool
checkKCoKindAndOptionA2Coercions =
    let
        -- Heterogeneous levity-polymorphic KCoKind:
        -- forall (r1 :: RuntimeRep) (r2 :: RuntimeRep) (a1 :: TYPE r1) (a2 :: TYPE r2).
        --   (c :: (a1 :: TYPE r1) ~ (a2 :: TYPE r2)) =>
        --   (forall (b :: TYPE r1). Bool) -> (forall (b :: TYPE r2). Bool)
        --   via CoAllD ModeP (CoRefl unmatchableTy) (KCoTy (CoTypeHead SortType (CoTypeHeadRep (CoKindDom (KCoKind c))))) (CoRefl boolTy)
        kcoKindRepBridge =
            ETLam
                ModeP
                (kVal TRuntimeRep)
                ( ETLam
                    ModeP
                    (kVal TRuntimeRep)
                    ( ETLam
                        ModeP
                        (kTypeRep (TVar n1))
                        ( ETLam
                            ModeP
                            (kTypeRep (TVar n1))
                            ( ECoLam
                                (TVar n1)
                                (TVar n0)
                                ( ELam
                                    ModeP
                                    TMultMany
                                    (TAll ModeP unmatchableTy (kTypeRep (TVar n4)) boolTy)
                                    ( ECast
                                        (EVar n0)
                                        (CoAllD ModeP (CoRefl unmatchableTy) (KCoTy (CoTypeHead SortType (CoTypeHeadRep (CoKindDom (KCoKind (CoVar n1)))))) (CoRefl boolTy))
                                    )
                                )
                            )
                        )
                    )
                )
        expectedBridgeTy =
            TAll
                ModeP
                unmatchableTy
                (kVal TRuntimeRep)
                ( TAll
                    ModeP
                    unmatchableTy
                    (kVal TRuntimeRep)
                    ( TAll
                        ModeP
                        unmatchableTy
                        (kTypeRep (TVar n1))
                        ( TAll
                            ModeP
                            unmatchableTy
                            (kTypeRep (TVar n1))
                            ( TCoArr
                                (kTypeRep (TVar n3))
                                (kTypeRep (TVar n2))
                                (TVar n1)
                                (TVar n0)
                                ( tArrLifted
                                    ModeP
                                    unmatchableTy
                                    TMultMany
                                    (TAll ModeP unmatchableTy (kTypeRep (TVar n4)) boolTy)
                                    (TAll ModeP unmatchableTy (kTypeRep (TVar n3)) boolTy)
                                )
                            )
                        )
                    )
                )
        okBridge = acceptsAt sigA2 kcoKindRepBridge expectedBridgeTy
        -- Option A2 nominal congruence and decomposition coercions:
        checkRepCo c r1 r2 =
            acceptsAt
                sigA2
                (ELam ModeP TMultMany (TAll ModeP unmatchableTy (kTypeRep r1) boolTy) (ECast (EVar n0) (CoAllD ModeP (CoRefl unmatchableTy) (KCoTy (CoTypeHead SortType c)) (CoRefl boolTy))))
                (tArrLifted ModeP unmatchableTy TMultMany (TAll ModeP unmatchableTy (kTypeRep r1) boolTy) (TAll ModeP unmatchableTy (kTypeRep r2) boolTy))
        repHeadCo = CoTypeHeadRep (CoTypeHead SortType (CoRefl intRepTy))
        boxedLevCo = CoRepBoxed (CoRepBoxedLev (CoRepBoxed (CoRefl (TLevVal LevLifted))))
        tupNthCo = CoRepTupleNth n1 (CoRepTuple [CoRefl intRepTy, CoRefl wordRepTy])
        sumNthCo = CoRepSumNth n0 (CoRepSum [CoRefl intRepTy, CoRefl wordRepTy])
        stDomCo = CoStatePrimDom (CoStatePrim (CoRefl boolTy))
        utRepCo = CoUTupleRepNth n0 (CoUTuple [CoRefl intRepTy] [CoRefl (TPrim PInt)])
        utElemCo = CoUTupleElemNth n0 (CoUTuple [CoRefl intRepTy] [CoRefl (TPrim PInt)])
        usRepCo = CoUSumRepNth n1 (CoUSum [CoRefl intRepTy, CoRefl wordRepTy] [CoRefl (TPrim PInt), CoRefl (TPrim PWord)])
        usElemCo = CoUSumElemNth n1 (CoUSum [CoRefl intRepTy, CoRefl wordRepTy] [CoRefl (TPrim PInt), CoRefl (TPrim PWord)])
        okRepCos =
            checkRepCo repHeadCo intRepTy intRepTy
                && checkRepCo boxedLevCo liftedRepTy liftedRepTy
                && checkRepCo tupNthCo wordRepTy wordRepTy
                && checkRepCo sumNthCo intRepTy intRepTy
                && checkRepCo utRepCo intRepTy intRepTy
                && checkRepCo usRepCo wordRepTy wordRepTy
        okStateDomCo =
            acceptsAt
                sigA2
                (ELam ModeP TMultMany boolTy (ECast (EVar n0) stDomCo))
                (tArrLifted ModeP unmatchableTy TMultMany boolTy boolTy)
        okElemCos =
            acceptsAt
                sigA2
                (ELam ModeP TMultMany (TPrim PInt) (ECast (EVar n0) utElemCo))
                (TArr ModeP unmatchableTy TMultMany intHeadTy intHeadTy (TPrim PInt) (TPrim PInt))
                && acceptsAt
                    sigA2
                    (ELam ModeP TMultMany (TPrim PWord) (ECast (EVar n0) usElemCo))
                    (TArr ModeP unmatchableTy TMultMany wordHeadTy wordHeadTy (TPrim PWord) (TPrim PWord))
        -- Representational projections RCoUTupleElem and RCoUSumElem
        okRCoProj = case wfSig sigA2 of
            Nothing -> False
            Just _ ->
                let utR = RCoUTupleElem n1 (RCoUTuple [intRepTy, liftedRepTy] [RCoRefl (TPrim PInt), RCoNew n1 []])
                    usR = RCoUSumElem n1 (RCoUSum [intRepTy, liftedRepTy] [RCoRefl (TPrim PInt), RCoNew n1 []])
                 in case (checkRCoClosed sigA2 utR, checkRCoClosed sigA2 usR) of
                        (Just (RCoChecked _ _ _ l1 r1 d1), Just (RCoChecked _ _ _ l2 r2 d2)) ->
                            rcoSize d1 > 0 && rcoSize d2 > 0 && l1 == wrapBoolTy && r1 == boolTy && l2 == wrapBoolTy && r2 == boolTy
                        _ -> False
     in
        okBridge && okRepCos && okStateDomCo && okElemCos && okRCoProj

-- | Option A2 kernel test suite.
optionA2Tests :: [(String, Bool)]
optionA2Tests =
    [ ("Option A2: all 172 total GHC primops (41 unary + 131 binary) check, evaluate, and erase at 64-bit", checkAll172PrimOps Int64Bits)
    , ("Option A2: all 172 total GHC primops (41 unary + 131 binary) check, evaluate, and erase at 32-bit", checkAll172PrimOps Int32Bits)
    , ("Option A2: ill-typed primop applications fail closed", checkPrimOpNegatives)
    , ("Option A2: unboxed tuples (arity 0..3), casts, evaluation, and negative controls", checkUnboxedTuples)
    , ("Option A2: unboxed sums (arity 2..3), casts, evaluation, and negative controls", checkUnboxedSums)
    , ("Option A2: IsConcreteRep on ELam and LiftedRep enforcement on ELamR/ELet/EFix", checkRepAndLiftednessRules)
    , ("Option A2: levity-polymorphic KCoKind and representation/tuple/sum coercions", checkKCoKindAndOptionA2Coercions)
    ]

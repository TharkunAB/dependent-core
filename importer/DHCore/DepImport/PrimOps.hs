{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Fail-closed recognition of pure GHC primitive types, literals, and primops.

This module maps GHC Core primitive 'TyCon's, 'Literal's, and 'PrimOp's into
the total machine primitive definitions in "DHCore.Dep.Prim.Ops". Partial,
unchecked, symbolic, and hardware-dependent primitives fail closed with
explicit diagnostics.

This module imports the GHC API and belongs strictly under @importer/@ so
that the standalone checker executable never links @libHSghc@.
-}
module DHCore.DepImport.PrimOps (
    platformNativeIntWidth,
    recognizeExtPrimTyCon,
    recognizeExtPrimTy,
    recognizeExtPrimLit,
    recognizeExtPrimId,
    recognizePrimOp1,
    recognizePrimOp2,
) where

import DHCore.Dep.Prim (Binary (..), Signed (..))
import DHCore.Dep.Prim.IntAdd (IntWidth (..))
import DHCore.Dep.Prim.Ops (
    ArithOp (..),
    BitOp (..),
    BitWidth (..),
    CmpOp (..),
    ExtPrimLit (..),
    ExtPrimTy (..),
    PrimOp1 (..),
    PrimOp2 (..),
    fromPrimLit,
    nullAddrLit,
 )
import DHCoreHost.Prim (bigNatLit, charLit, doubleBits, floatBits, intLit, wordLit)
import GHC.Builtin.KnownKeys (nullAddrIdKey)
import GHC.Builtin.PrimOps (PrimOp (..))
import GHC.Builtin.WiredIn.Prim (
    addrPrimTy,
    addrPrimTyCon,
    byteArrayPrimTyCon,
    charPrimTyCon,
    doublePrimTyCon,
    floatPrimTyCon,
    int16PrimTyCon,
    int32PrimTyCon,
    int64PrimTyCon,
    int8PrimTyCon,
    intPrimTyCon,
    word16PrimTyCon,
    word32PrimTyCon,
    word64PrimTyCon,
    word8PrimTyCon,
    wordPrimTyCon,
 )
import GHC.Builtin.WiredIn.Types (unboxedUnitDataCon, unboxedUnitTy, unboxedUnitTyCon)
import GHC.Core.DataCon (dataConWorkId)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.TyCon (TyCon)
import GHC.Core.Type (coreView)
import GHC.Float (castDoubleToWord64, castFloatToWord32)
import GHC.Platform (
    Platform,
    PlatformWordSize (..),
    platformMaxInt,
    platformMaxWord,
    platformMinInt,
    platformWordSize,
 )
import GHC.Types.Id (Id, idType)
import GHC.Types.Literal (LitNumType (..), Literal (..))
import GHC.Types.Literal.Floating (
    LitFloatingType (..),
    litFloatingToHostDouble,
    litFloatingToHostFloat,
 )
import GHC.Types.Unique (hasKey)
import GHC.Utils.Outputable (Outputable, ppr, showSDocUnsafe)
import Numeric.Natural (Natural)

{- Note [Fail-closed primitive recognition]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every recognition function in this module accepts only primitives whose exact
total semantics exist in "DHCore.Dep.Prim.Ops":

  * 'recognizeExtPrimTyCon' maps the 16 pure primitive type constructors
    (native Int#/Word#, Char#, Float#, Double#, ByteArray#, (# #), Addr#, and
    fixed-width Int8#..Int64# / Word8#..Word64#).
  * 'recognizeExtPrimLit' checks exact target-platform bounds for Int#/Word#
    and exact two's-complement / unsigned bounds for fixed-width numeric
    literals, preserves exact IEEE-754 bit patterns for Float#/Double#, maps
    LitNullAddr to nullAddrLit, and rejects LitString, LitLabel, and
    LitRubbish.
  * 'recognizePrimOp1' and 'recognizePrimOp2' accept only the 41 unary and
    131 binary total pure primops in 'PrimOp1' and 'PrimOp2'. Division,
    remainder, chr#, unchecked shifts, floating-point arithmetic, address-int
    casts, FFI, and stateful primops return 'Left' with a diagnostic reason.
-}

-- | Format a GHC compiler value for diagnostics.
pp :: (Outputable a) => a -> String
pp = showSDocUnsafe . ppr

-- | Convert the target platform word size into a kernel 'IntWidth'.
platformNativeIntWidth :: Platform -> Either String IntWidth
platformNativeIntWidth platform = case platformWordSize platform of
    PW4 -> Right Int32Bits
    PW8 -> Right Int64Bits

-- | Encode a nonnegative host magnitude into canonical bijective 'Binary'.
encodeBinary :: Natural -> Binary
encodeBinary n
    | n == 0 = BZero
    | otherwise = case (n - 1) `quotRem` 2 of
        (q, 0) -> B1 (encodeBinary q)
        (q, _) -> B2 (encodeBinary q)

-- | Encode a host integer into canonical 'Signed'.
encodeSigned :: Integer -> Signed
encodeSigned n
    | n < 0 = Negative (encodeBinary (fromInteger (negate n - 1)))
    | otherwise = Nonnegative (encodeBinary (fromInteger n))

-- | Recognize a GHC primitive 'TyCon' covered by 'ExtPrimTy'.
recognizeExtPrimTyCon :: TyCon -> Maybe ExtPrimTy
recognizeExtPrimTyCon tc
    | tc == intPrimTyCon = Just EPInt
    | tc == charPrimTyCon = Just EPChar
    | tc == wordPrimTyCon = Just EPWord
    | tc == floatPrimTyCon = Just EPFloat
    | tc == doublePrimTyCon = Just EPDouble
    | tc == byteArrayPrimTyCon = Just EPByteArray
    | tc == unboxedUnitTyCon = Just EPUnit
    | tc == addrPrimTyCon = Just EPAddr
    | tc == int8PrimTyCon = Just EPInt8
    | tc == int16PrimTyCon = Just EPInt16
    | tc == int32PrimTyCon = Just EPInt32
    | tc == int64PrimTyCon = Just EPInt64
    | tc == word8PrimTyCon = Just EPWord8
    | tc == word16PrimTyCon = Just EPWord16
    | tc == word32PrimTyCon = Just EPWord32
    | tc == word64PrimTyCon = Just EPWord64
    | otherwise = Nothing

-- | Recognize a nullary GHC Core primitive type covered by 'ExtPrimTy'.
recognizeExtPrimTy :: R.Type -> Maybe ExtPrimTy
recognizeExtPrimTy ty
    | Just ty' <- coreView ty = recognizeExtPrimTy ty'
    | R.TyConApp tc [] <- ty = recognizeExtPrimTyCon tc
    | otherwise = Nothing

-- | Check an inclusive integer bound before constructing a literal.
checkRange :: String -> Integer -> Integer -> Integer -> (Integer -> ExtPrimLit) -> Either String ExtPrimLit
checkRange label lo hi n mk
    | lo <= n && n <= hi = Right (mk n)
    | otherwise = Left (label ++ " literal outside range: " ++ show n)

-- | Recognize a pure GHC Core 'Literal' with exact range and bit checks.
recognizeExtPrimLit :: Platform -> Literal -> Either String ExtPrimLit
recognizeExtPrimLit platform lit = case lit of
    LitNumber LitNumInt n
        | platformMinInt platform <= n && n <= platformMaxInt platform ->
            Right (fromPrimLit (intLit n))
        | otherwise ->
            Left ("Int# literal outside target range: " ++ show n)
    LitNumber LitNumWord n
        | 0 <= n && n <= platformMaxWord platform ->
            Right (fromPrimLit (wordLit (fromInteger n)))
        | otherwise ->
            Left ("Word# literal outside target range: " ++ show n)
    LitNumber LitNumBigNat n
        | n >= 0 -> Right (fromPrimLit (bigNatLit (fromInteger n)))
        | otherwise -> Left ("negative BigNat# literal: " ++ show n)
    LitNumber LitNumInt8 n ->
        checkRange "Int8#" (-128) 127 n (ELInt8 . encodeSigned)
    LitNumber LitNumInt16 n ->
        checkRange "Int16#" (-32768) 32767 n (ELInt16 . encodeSigned)
    LitNumber LitNumInt32 n ->
        checkRange "Int32#" (-2147483648) 2147483647 n (ELInt32 . encodeSigned)
    LitNumber LitNumInt64 n ->
        checkRange "Int64#" (-9223372036854775808) 9223372036854775807 n (ELInt64 . encodeSigned)
    LitNumber LitNumWord8 n ->
        checkRange "Word8#" 0 255 n (ELWord8 . encodeBinary . fromInteger)
    LitNumber LitNumWord16 n ->
        checkRange "Word16#" 0 65535 n (ELWord16 . encodeBinary . fromInteger)
    LitNumber LitNumWord32 n ->
        checkRange "Word32#" 0 4294967295 n (ELWord32 . encodeBinary . fromInteger)
    LitNumber LitNumWord64 n ->
        checkRange "Word64#" 0 18446744073709551615 n (ELWord64 . encodeBinary . fromInteger)
    LitChar c ->
        Right (fromPrimLit (charLit c))
    LitFloating LitFloat f ->
        Right (fromPrimLit (floatBits (castFloatToWord32 (litFloatingToHostFloat f))))
    LitFloating LitDouble d ->
        Right (fromPrimLit (doubleBits (castDoubleToWord64 (litFloatingToHostDouble d))))
    LitNullAddr ->
        Right nullAddrLit
    LitString _ ->
        Left "unsupported symbolic string literal (LitString): use string unpacker"
    LitLabel _ _ ->
        Left ("unsupported linker label literal (LitLabel): " ++ pp lit)
    LitRubbish _ _ ->
        Left ("unsupported rubbish literal (LitRubbish): " ++ pp lit)

-- | Recognize a wired-in pseudo-literal primitive identifier (@nullAddr#@ or @(# #)@).
recognizeExtPrimId :: Id -> Maybe ExtPrimLit
recognizeExtPrimId v
    | v `hasKey` nullAddrIdKey && idType v `eqType` addrPrimTy = Just nullAddrLit
    | v == dataConWorkId unboxedUnitDataCon && idType v `eqType` unboxedUnitTy = Just ELUnit
    | otherwise = Nothing

-- | Recognize a pure total unary GHC 'PrimOp' modeled by 'PrimOp1'.
recognizePrimOp1 :: PrimOp -> Either String PrimOp1
recognizePrimOp1 op = case op of
    IntNegOp -> Right OpIntNeg
    WordNotOp -> Right OpWordNot
    IntToWordOp -> Right OpInt2Word
    WordToIntOp -> Right OpWord2Int
    OrdOp -> Right OpOrd
    Int8NegOp -> Right (OpIntSNeg W8)
    Int16NegOp -> Right (OpIntSNeg W16)
    Int32NegOp -> Right (OpIntSNeg W32)
    Int64NegOp -> Right (OpIntSNeg W64)
    IntToInt8Op -> Right (OpIntToIntS W8)
    IntToInt16Op -> Right (OpIntToIntS W16)
    IntToInt32Op -> Right (OpIntToIntS W32)
    IntToInt64Op -> Right (OpIntToIntS W64)
    Int8ToIntOp -> Right (OpIntSToInt W8)
    Int16ToIntOp -> Right (OpIntSToInt W16)
    Int32ToIntOp -> Right (OpIntSToInt W32)
    Int64ToIntOp -> Right (OpIntSToInt W64)
    Int8ToWord8Op -> Right (OpIntSToWordS W8)
    Int16ToWord16Op -> Right (OpIntSToWordS W16)
    Int32ToWord32Op -> Right (OpIntSToWordS W32)
    Int64ToWord64Op -> Right (OpIntSToWordS W64)
    Word8NotOp -> Right (OpWordSNot W8)
    Word16NotOp -> Right (OpWordSNot W16)
    Word32NotOp -> Right (OpWordSNot W32)
    Word64NotOp -> Right (OpWordSNot W64)
    WordToWord8Op -> Right (OpWordToWordS W8)
    WordToWord16Op -> Right (OpWordToWordS W16)
    WordToWord32Op -> Right (OpWordToWordS W32)
    WordToWord64Op -> Right (OpWordToWordS W64)
    Word8ToWordOp -> Right (OpWordSToWord W8)
    Word16ToWordOp -> Right (OpWordSToWord W16)
    Word32ToWordOp -> Right (OpWordSToWord W32)
    Word64ToWordOp -> Right (OpWordSToWord W64)
    Word8ToInt8Op -> Right (OpWordSToIntS W8)
    Word16ToInt16Op -> Right (OpWordSToIntS W16)
    Word32ToInt32Op -> Right (OpWordSToIntS W32)
    Word64ToInt64Op -> Right (OpWordSToIntS W64)
    CastFloatToWord32Op -> Right OpFloatToWord32
    CastWord32ToFloatOp -> Right OpWord32ToFloat
    CastDoubleToWord64Op -> Right OpDoubleToWord64
    CastWord64ToDoubleOp -> Right OpWord64ToDouble
    ChrOp ->
        Left "excluded partial unary primop: chr# (unchecked outside Unicode code point range)"
    FloatNegOp -> excludedFloatUnary op
    FloatFabsOp -> excludedFloatUnary op
    FloatToIntOp -> excludedFloatUnary op
    FloatToDoubleOp -> excludedFloatUnary op
    DoubleNegOp -> excludedFloatUnary op
    DoubleFabsOp -> excludedFloatUnary op
    DoubleToIntOp -> excludedFloatUnary op
    DoubleToFloatOp -> excludedFloatUnary op
    IntToFloatOp -> excludedFloatUnary op
    IntToDoubleOp -> excludedFloatUnary op
    WordToFloatOp -> excludedFloatUnary op
    WordToDoubleOp -> excludedFloatUnary op
    AddrToIntOp -> Left ("excluded address-integer cast primop: " ++ pp op)
    IntToAddrOp -> Left ("excluded address-integer cast primop: " ++ pp op)
    _ -> Left ("unsupported unary primop: " ++ pp op)
  where
    excludedFloatUnary p = Left ("excluded floating-point unary primop: " ++ pp p)

-- | Recognize a pure total binary GHC 'PrimOp' modeled by 'PrimOp2'.
recognizePrimOp2 :: PrimOp -> Either String PrimOp2
recognizePrimOp2 op = case op of
    -- Native Int# arithmetic and comparisons
    IntAddOp -> Right (OpIntArith ArithAdd)
    IntSubOp -> Right (OpIntArith ArithSub)
    IntMulOp -> Right (OpIntArith ArithMul)
    IntEqOp -> Right (OpIntCmp CmpEq)
    IntNeOp -> Right (OpIntCmp CmpNe)
    IntLtOp -> Right (OpIntCmp CmpLt)
    IntLeOp -> Right (OpIntCmp CmpLe)
    IntGtOp -> Right (OpIntCmp CmpGt)
    IntGeOp -> Right (OpIntCmp CmpGe)
    -- Native Word# arithmetic, bitwise, and comparisons
    WordAddOp -> Right (OpWordArith ArithAdd)
    WordSubOp -> Right (OpWordArith ArithSub)
    WordMulOp -> Right (OpWordArith ArithMul)
    WordAndOp -> Right (OpWordBit BitAnd)
    WordOrOp -> Right (OpWordBit BitOr)
    WordXorOp -> Right (OpWordBit BitXor)
    WordEqOp -> Right (OpWordCmp CmpEq)
    WordNeOp -> Right (OpWordCmp CmpNe)
    WordLtOp -> Right (OpWordCmp CmpLt)
    WordLeOp -> Right (OpWordCmp CmpLe)
    WordGtOp -> Right (OpWordCmp CmpGt)
    WordGeOp -> Right (OpWordCmp CmpGe)
    -- Fixed-width Int8#
    Int8AddOp -> Right (OpIntSArith W8 ArithAdd)
    Int8SubOp -> Right (OpIntSArith W8 ArithSub)
    Int8MulOp -> Right (OpIntSArith W8 ArithMul)
    Int8EqOp -> Right (OpIntSCmp W8 CmpEq)
    Int8NeOp -> Right (OpIntSCmp W8 CmpNe)
    Int8LtOp -> Right (OpIntSCmp W8 CmpLt)
    Int8LeOp -> Right (OpIntSCmp W8 CmpLe)
    Int8GtOp -> Right (OpIntSCmp W8 CmpGt)
    Int8GeOp -> Right (OpIntSCmp W8 CmpGe)
    -- Fixed-width Int16#
    Int16AddOp -> Right (OpIntSArith W16 ArithAdd)
    Int16SubOp -> Right (OpIntSArith W16 ArithSub)
    Int16MulOp -> Right (OpIntSArith W16 ArithMul)
    Int16EqOp -> Right (OpIntSCmp W16 CmpEq)
    Int16NeOp -> Right (OpIntSCmp W16 CmpNe)
    Int16LtOp -> Right (OpIntSCmp W16 CmpLt)
    Int16LeOp -> Right (OpIntSCmp W16 CmpLe)
    Int16GtOp -> Right (OpIntSCmp W16 CmpGt)
    Int16GeOp -> Right (OpIntSCmp W16 CmpGe)
    -- Fixed-width Int32#
    Int32AddOp -> Right (OpIntSArith W32 ArithAdd)
    Int32SubOp -> Right (OpIntSArith W32 ArithSub)
    Int32MulOp -> Right (OpIntSArith W32 ArithMul)
    Int32EqOp -> Right (OpIntSCmp W32 CmpEq)
    Int32NeOp -> Right (OpIntSCmp W32 CmpNe)
    Int32LtOp -> Right (OpIntSCmp W32 CmpLt)
    Int32LeOp -> Right (OpIntSCmp W32 CmpLe)
    Int32GtOp -> Right (OpIntSCmp W32 CmpGt)
    Int32GeOp -> Right (OpIntSCmp W32 CmpGe)
    -- Fixed-width Int64#
    Int64AddOp -> Right (OpIntSArith W64 ArithAdd)
    Int64SubOp -> Right (OpIntSArith W64 ArithSub)
    Int64MulOp -> Right (OpIntSArith W64 ArithMul)
    Int64EqOp -> Right (OpIntSCmp W64 CmpEq)
    Int64NeOp -> Right (OpIntSCmp W64 CmpNe)
    Int64LtOp -> Right (OpIntSCmp W64 CmpLt)
    Int64LeOp -> Right (OpIntSCmp W64 CmpLe)
    Int64GtOp -> Right (OpIntSCmp W64 CmpGt)
    Int64GeOp -> Right (OpIntSCmp W64 CmpGe)
    -- Fixed-width Word8#
    Word8AddOp -> Right (OpWordSArith W8 ArithAdd)
    Word8SubOp -> Right (OpWordSArith W8 ArithSub)
    Word8MulOp -> Right (OpWordSArith W8 ArithMul)
    Word8AndOp -> Right (OpWordSBit W8 BitAnd)
    Word8OrOp -> Right (OpWordSBit W8 BitOr)
    Word8XorOp -> Right (OpWordSBit W8 BitXor)
    Word8EqOp -> Right (OpWordSCmp W8 CmpEq)
    Word8NeOp -> Right (OpWordSCmp W8 CmpNe)
    Word8LtOp -> Right (OpWordSCmp W8 CmpLt)
    Word8LeOp -> Right (OpWordSCmp W8 CmpLe)
    Word8GtOp -> Right (OpWordSCmp W8 CmpGt)
    Word8GeOp -> Right (OpWordSCmp W8 CmpGe)
    -- Fixed-width Word16#
    Word16AddOp -> Right (OpWordSArith W16 ArithAdd)
    Word16SubOp -> Right (OpWordSArith W16 ArithSub)
    Word16MulOp -> Right (OpWordSArith W16 ArithMul)
    Word16AndOp -> Right (OpWordSBit W16 BitAnd)
    Word16OrOp -> Right (OpWordSBit W16 BitOr)
    Word16XorOp -> Right (OpWordSBit W16 BitXor)
    Word16EqOp -> Right (OpWordSCmp W16 CmpEq)
    Word16NeOp -> Right (OpWordSCmp W16 CmpNe)
    Word16LtOp -> Right (OpWordSCmp W16 CmpLt)
    Word16LeOp -> Right (OpWordSCmp W16 CmpLe)
    Word16GtOp -> Right (OpWordSCmp W16 CmpGt)
    Word16GeOp -> Right (OpWordSCmp W16 CmpGe)
    -- Fixed-width Word32#
    Word32AddOp -> Right (OpWordSArith W32 ArithAdd)
    Word32SubOp -> Right (OpWordSArith W32 ArithSub)
    Word32MulOp -> Right (OpWordSArith W32 ArithMul)
    Word32AndOp -> Right (OpWordSBit W32 BitAnd)
    Word32OrOp -> Right (OpWordSBit W32 BitOr)
    Word32XorOp -> Right (OpWordSBit W32 BitXor)
    Word32EqOp -> Right (OpWordSCmp W32 CmpEq)
    Word32NeOp -> Right (OpWordSCmp W32 CmpNe)
    Word32LtOp -> Right (OpWordSCmp W32 CmpLt)
    Word32LeOp -> Right (OpWordSCmp W32 CmpLe)
    Word32GtOp -> Right (OpWordSCmp W32 CmpGt)
    Word32GeOp -> Right (OpWordSCmp W32 CmpGe)
    -- Fixed-width Word64#
    Word64AddOp -> Right (OpWordSArith W64 ArithAdd)
    Word64SubOp -> Right (OpWordSArith W64 ArithSub)
    Word64MulOp -> Right (OpWordSArith W64 ArithMul)
    Word64AndOp -> Right (OpWordSBit W64 BitAnd)
    Word64OrOp -> Right (OpWordSBit W64 BitOr)
    Word64XorOp -> Right (OpWordSBit W64 BitXor)
    Word64EqOp -> Right (OpWordSCmp W64 CmpEq)
    Word64NeOp -> Right (OpWordSCmp W64 CmpNe)
    Word64LtOp -> Right (OpWordSCmp W64 CmpLt)
    Word64LeOp -> Right (OpWordSCmp W64 CmpLe)
    Word64GtOp -> Right (OpWordSCmp W64 CmpGt)
    Word64GeOp -> Right (OpWordSCmp W64 CmpGe)
    -- Char# comparisons
    CharEqOp -> Right (OpCharCmp CmpEq)
    CharNeOp -> Right (OpCharCmp CmpNe)
    CharLtOp -> Right (OpCharCmp CmpLt)
    CharLeOp -> Right (OpCharCmp CmpLe)
    CharGtOp -> Right (OpCharCmp CmpGt)
    CharGeOp -> Right (OpCharCmp CmpGe)
    -- Addr# arithmetic and comparisons
    AddrAddOp -> Right OpAddrPlus
    AddrSubOp -> Right OpAddrMinus
    AddrEqOp -> Right (OpAddrCmp CmpEq)
    AddrNeOp -> Right (OpAddrCmp CmpNe)
    AddrLtOp -> Right (OpAddrCmp CmpLt)
    AddrLeOp -> Right (OpAddrCmp CmpLe)
    AddrGtOp -> Right (OpAddrCmp CmpGt)
    AddrGeOp -> Right (OpAddrCmp CmpGe)
    -- Float# IEEE-754 exact comparisons
    FloatEqOp -> Right (OpFloatCmp CmpEq)
    FloatNeOp -> Right (OpFloatCmp CmpNe)
    FloatLtOp -> Right (OpFloatCmp CmpLt)
    FloatLeOp -> Right (OpFloatCmp CmpLe)
    FloatGtOp -> Right (OpFloatCmp CmpGt)
    FloatGeOp -> Right (OpFloatCmp CmpGe)
    -- Double# IEEE-754 exact comparisons
    DoubleEqOp -> Right (OpDoubleCmp CmpEq)
    DoubleNeOp -> Right (OpDoubleCmp CmpNe)
    DoubleLtOp -> Right (OpDoubleCmp CmpLt)
    DoubleLeOp -> Right (OpDoubleCmp CmpLe)
    DoubleGtOp -> Right (OpDoubleCmp CmpGt)
    DoubleGeOp -> Right (OpDoubleCmp CmpGe)
    -- Excluded partial division and remainder ops
    IntQuotOp -> excludedDiv op
    IntRemOp -> excludedDiv op
    IntQuotRemOp -> excludedDiv op
    WordQuotOp -> excludedDiv op
    WordRemOp -> excludedDiv op
    WordQuotRemOp -> excludedDiv op
    Int8QuotOp -> excludedDiv op
    Int8RemOp -> excludedDiv op
    Int8QuotRemOp -> excludedDiv op
    Int16QuotOp -> excludedDiv op
    Int16RemOp -> excludedDiv op
    Int16QuotRemOp -> excludedDiv op
    Int32QuotOp -> excludedDiv op
    Int32RemOp -> excludedDiv op
    Int32QuotRemOp -> excludedDiv op
    Int64QuotOp -> excludedDiv op
    Int64RemOp -> excludedDiv op
    Word8QuotOp -> excludedDiv op
    Word8RemOp -> excludedDiv op
    Word8QuotRemOp -> excludedDiv op
    Word16QuotOp -> excludedDiv op
    Word16RemOp -> excludedDiv op
    Word16QuotRemOp -> excludedDiv op
    Word32QuotOp -> excludedDiv op
    Word32RemOp -> excludedDiv op
    Word32QuotRemOp -> excludedDiv op
    Word64QuotOp -> excludedDiv op
    Word64RemOp -> excludedDiv op
    AddrRemOp -> excludedDiv op
    -- Excluded unchecked shift ops
    IntSllOp -> excludedShift op
    IntSraOp -> excludedShift op
    IntSrlOp -> excludedShift op
    WordSllOp -> excludedShift op
    WordSrlOp -> excludedShift op
    Int8SllOp -> excludedShift op
    Int8SraOp -> excludedShift op
    Int8SrlOp -> excludedShift op
    Int16SllOp -> excludedShift op
    Int16SraOp -> excludedShift op
    Int16SrlOp -> excludedShift op
    Int32SllOp -> excludedShift op
    Int32SraOp -> excludedShift op
    Int32SrlOp -> excludedShift op
    Int64SllOp -> excludedShift op
    Int64SraOp -> excludedShift op
    Int64SrlOp -> excludedShift op
    Word8SllOp -> excludedShift op
    Word8SrlOp -> excludedShift op
    Word16SllOp -> excludedShift op
    Word16SrlOp -> excludedShift op
    Word32SllOp -> excludedShift op
    Word32SrlOp -> excludedShift op
    Word64SllOp -> excludedShift op
    Word64SrlOp -> excludedShift op
    -- Excluded floating-point arithmetic ops
    FloatAddOp -> excludedFloatArith op
    FloatSubOp -> excludedFloatArith op
    FloatMulOp -> excludedFloatArith op
    FloatDivOp -> excludedFloatArith op
    FloatMinOp -> excludedFloatArith op
    FloatMaxOp -> excludedFloatArith op
    FloatPowerOp -> excludedFloatArith op
    DoubleAddOp -> excludedFloatArith op
    DoubleSubOp -> excludedFloatArith op
    DoubleMulOp -> excludedFloatArith op
    DoubleDivOp -> excludedFloatArith op
    DoubleMinOp -> excludedFloatArith op
    DoubleMaxOp -> excludedFloatArith op
    DoublePowerOp -> excludedFloatArith op
    _ -> Left ("unsupported binary primop: " ++ pp op)
  where
    excludedDiv p = Left ("excluded partial division/remainder primop: " ++ pp p)
    excludedShift p = Left ("excluded unchecked shift primop: " ++ pp p)
    excludedFloatArith p = Left ("excluded floating-point arithmetic primop: " ++ pp p)

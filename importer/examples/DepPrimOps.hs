{-# LANGUAGE ExtendedLiterals #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
{-# LANGUAGE NoImplicitPrelude #-}

{- | Fixture module exercising pure machine primitive types, literals, and primops.

Positive bindings cover all total primitive families modeled by
"DHCore.Dep.Prim.Ops". Concrete @fold*@ bindings supply constant-folding
cross-checks between GHC @-O0@/@-O2@ Core and 'evalPrimOp1'/'evalPrimOp2'.
Negative @neg*@ bindings exercise partial, unchecked, and hardware-dependent
primops that "DHCore.DepImport.PrimOps" must reject fail-closed.
-}
module DepPrimOps where

import GHC.Exts

-- ---------------------------------------------------------------------------
-- Parameterized positive bindings (always preserve PrimOp applications in Core)
-- ---------------------------------------------------------------------------

{-# NOINLINE posIntAdd #-}
posIntAdd :: Int# -> Int# -> Int#
posIntAdd x y = x +# y

{-# NOINLINE posIntSub #-}
posIntSub :: Int# -> Int# -> Int#
posIntSub x y = x -# y

{-# NOINLINE posIntMul #-}
posIntMul :: Int# -> Int# -> Int#
posIntMul x y = x *# y

{-# NOINLINE posIntNeg #-}
posIntNeg :: Int# -> Int#
posIntNeg x = negateInt# x

{-# NOINLINE posIntCmp #-}
posIntCmp :: Int# -> Int# -> Int#
posIntCmp x y = (x ==# y) +# (x /=# y) +# (x <# y) +# (x <=# y) +# (x ># y) +# (x >=# y)

{-# NOINLINE posIntWordConv #-}
posIntWordConv :: Int# -> Int#
posIntWordConv x = word2Int# (not# (int2Word# x))

{-# NOINLINE posWordArith #-}
posWordArith :: Word# -> Word# -> Word#
posWordArith x y = (x `plusWord#` y) `minusWord#` (x `timesWord#` y)

{-# NOINLINE posWordBit #-}
posWordBit :: Word# -> Word# -> Word#
posWordBit x y = (x `and#` y) `or#` (x `xor#` y)

{-# NOINLINE posWordCmp #-}
posWordCmp :: Word# -> Word# -> Int#
posWordCmp x y = (x `eqWord#` y) +# (x `neWord#` y) +# (x `ltWord#` y) +# (x `leWord#` y) +# (x `gtWord#` y) +# (x `geWord#` y)

{-# NOINLINE posCharOrd #-}
posCharOrd :: Char# -> Int#
posCharOrd c = ord# c

{-# NOINLINE posCharCmp #-}
posCharCmp :: Char# -> Char# -> Int#
posCharCmp a b = (a `eqChar#` b) +# (a `neChar#` b) +# (a `ltChar#` b) +# (a `leChar#` b) +# (a `gtChar#` b) +# (a `geChar#` b)

{-# NOINLINE posInt8Ops #-}
posInt8Ops :: Int8# -> Int8# -> Int#
posInt8Ops x y =
    int8ToInt# (negateInt8# ((x `plusInt8#` y) `subInt8#` (x `timesInt8#` intToInt8# (int8ToInt# y))))
        +# (x `ltInt8#` y)
        +# (word8ToInt8# (int8ToWord8# x) `eqInt8#` x)

{-# NOINLINE posInt16Ops #-}
posInt16Ops :: Int16# -> Int16# -> Int#
posInt16Ops x y =
    int16ToInt# (negateInt16# ((x `plusInt16#` y) `subInt16#` (x `timesInt16#` intToInt16# (int16ToInt# y))))
        +# (x `leInt16#` y)
        +# (word16ToInt16# (int16ToWord16# x) `neInt16#` y)

{-# NOINLINE posInt32Ops #-}
posInt32Ops :: Int32# -> Int32# -> Int#
posInt32Ops x y =
    int32ToInt# (negateInt32# ((x `plusInt32#` y) `subInt32#` (x `timesInt32#` intToInt32# (int32ToInt# y))))
        +# (x `gtInt32#` y)
        +# (word32ToInt32# (int32ToWord32# x) `geInt32#` y)

{-# NOINLINE posInt64Ops #-}
posInt64Ops :: Int64# -> Int64# -> Int#
posInt64Ops x y =
    int64ToInt# (negateInt64# ((x `plusInt64#` y) `subInt64#` (x `timesInt64#` intToInt64# (int64ToInt# y))))
        +# (x `eqInt64#` y)
        +# (word64ToInt64# (int64ToWord64# x) `ltInt64#` y)

{-# NOINLINE posWord8Ops #-}
posWord8Ops :: Word8# -> Word8# -> Int#
posWord8Ops x y =
    let z = notWord8# (((x `plusWord8#` y) `subWord8#` (x `timesWord8#` y)) `andWord8#` (x `orWord8#` y) `xorWord8#` wordToWord8# (word8ToWord# x))
     in (z `eqWord8#` y) +# (x `ltWord8#` y)

{-# NOINLINE posWord16Ops #-}
posWord16Ops :: Word16# -> Word16# -> Int#
posWord16Ops x y =
    let z = notWord16# (((x `plusWord16#` y) `subWord16#` (x `timesWord16#` y)) `andWord16#` (x `orWord16#` y) `xorWord16#` wordToWord16# (word16ToWord# x))
     in (z `neWord16#` y) +# (x `leWord16#` y)

{-# NOINLINE posWord32Ops #-}
posWord32Ops :: Word32# -> Word32# -> Int#
posWord32Ops x y =
    let z = notWord32# (((x `plusWord32#` y) `subWord32#` (x `timesWord32#` y)) `andWord32#` (x `orWord32#` y) `xorWord32#` wordToWord32# (word32ToWord# x))
     in (z `gtWord32#` y) +# (x `geWord32#` y)

{-# NOINLINE posWord64Ops #-}
posWord64Ops :: Word64# -> Word64# -> Int#
posWord64Ops x y =
    let z = not64# (((x `plusWord64#` y) `subWord64#` (x `timesWord64#` y)) `and64#` (x `or64#` y) `xor64#` wordToWord64# (word64ToWord# x))
     in (z `eqWord64#` y) +# (x `gtWord64#` y)

{-# NOINLINE posAddrOps #-}
posAddrOps :: Addr# -> Int# -> Int#
posAddrOps p n =
    let q = plusAddr# p n
     in (q `minusAddr#` nullAddr#) +# (p `eqAddr#` q) +# (p `neAddr#` q) +# (p `ltAddr#` q) +# (p `leAddr#` q) +# (p `gtAddr#` q) +# (p `geAddr#` q)

{-# NOINLINE posFloatBitCmp #-}
posFloatBitCmp :: Float# -> Float# -> Int#
posFloatBitCmp x y =
    let x' = castWord32ToFloat# (castFloatToWord32# x)
     in (x' `eqFloat#` y) +# (x' `neFloat#` y) +# (x' `ltFloat#` y) +# (x' `leFloat#` y) +# (x' `gtFloat#` y) +# (x' `geFloat#` y)

{-# NOINLINE posDoubleBitCmp #-}
posDoubleBitCmp :: Double# -> Double# -> Int#
posDoubleBitCmp x y =
    let x' = castWord64ToDouble# (castDoubleToWord64# x)
     in (x' ==## y) +# (x' /=## y) +# (x' <## y) +# (x' <=## y) +# (x' >## y) +# (x' >=## y)

{-# NOINLINE posUnitVal #-}
posUnitVal :: (# #) -> (# #)
posUnitVal _ = (# #)

-- ---------------------------------------------------------------------------
-- Concrete literal constant-folding cross-check bindings
-- ---------------------------------------------------------------------------

{-# NOINLINE foldIntAdd #-}
foldIntAdd :: (# #) -> Int#
foldIntAdd _ = 19# +# (-7#)

{-# NOINLINE foldIntWrap #-}
foldIntWrap :: (# #) -> Int#
foldIntWrap _ = 9223372036854775807# +# 1#

{-# NOINLINE foldIntSub #-}
foldIntSub :: (# #) -> Int#
foldIntSub _ = 5# -# 12#

{-# NOINLINE foldIntMul #-}
foldIntMul :: (# #) -> Int#
foldIntMul _ = (-6#) *# 7#

{-# NOINLINE foldIntNeg #-}
foldIntNeg :: (# #) -> Int#
foldIntNeg _ = negateInt# 42#

{-# NOINLINE foldIntNegMin #-}
foldIntNegMin :: (# #) -> Int#
foldIntNegMin _ = negateInt# (-9223372036854775808#)

{-# NOINLINE foldIntLt #-}
foldIntLt :: (# #) -> Int#
foldIntLt _ = (-3#) <# 2#

{-# NOINLINE foldInt2Word #-}
foldInt2Word :: (# #) -> Word#
foldInt2Word _ = int2Word# (-1#)

{-# NOINLINE foldWord2Int #-}
foldWord2Int :: (# #) -> Int#
foldWord2Int _ = word2Int# 18446744073709551615##

{-# NOINLINE foldWordAdd #-}
foldWordAdd :: (# #) -> Word#
foldWordAdd _ = 100## `plusWord#` 23##

{-# NOINLINE foldWordSubWrap #-}
foldWordSubWrap :: (# #) -> Word#
foldWordSubWrap _ = 0## `minusWord#` 1##

{-# NOINLINE foldWordMul #-}
foldWordMul :: (# #) -> Word#
foldWordMul _ = 17## `timesWord#` 19##

{-# NOINLINE foldWordAnd #-}
foldWordAnd :: (# #) -> Word#
foldWordAnd _ = 240## `and#` 170##

{-# NOINLINE foldWordOr #-}
foldWordOr :: (# #) -> Word#
foldWordOr _ = 240## `or#` 15##

{-# NOINLINE foldWordXor #-}
foldWordXor :: (# #) -> Word#
foldWordXor _ = 255## `xor#` 170##

{-# NOINLINE foldWordNot #-}
foldWordNot :: (# #) -> Word#
foldWordNot _ = not# 0##

{-# NOINLINE foldWordGt #-}
foldWordGt :: (# #) -> Int#
foldWordGt _ = 18446744073709551615## `gtWord#` 0##

{-# NOINLINE foldOrd #-}
foldOrd :: (# #) -> Int#
foldOrd _ = ord# 'λ'#

{-# NOINLINE foldCharLt #-}
foldCharLt :: (# #) -> Int#
foldCharLt _ = 'A'# `ltChar#` 'a'#

{-# NOINLINE foldInt8AddWrap #-}
foldInt8AddWrap :: (# #) -> Int8#
foldInt8AddWrap _ = 127#Int8 `plusInt8#` 1#Int8

{-# NOINLINE foldInt8NegMin #-}
foldInt8NegMin :: (# #) -> Int8#
foldInt8NegMin _ = negateInt8# (-128#Int8)

{-# NOINLINE foldInt16Mul #-}
foldInt16Mul :: (# #) -> Int16#
foldInt16Mul _ = (-200#Int16) `timesInt16#` 300#Int16

{-# NOINLINE foldInt32Sub #-}
foldInt32Sub :: (# #) -> Int32#
foldInt32Sub _ = (-2147483648#Int32) `subInt32#` 1#Int32

{-# NOINLINE foldInt64Add #-}
foldInt64Add :: (# #) -> Int64#
foldInt64Add _ = 9223372036854775807#Int64 `plusInt64#` 1#Int64

{-# NOINLINE foldIntToInt8 #-}
foldIntToInt8 :: (# #) -> Int8#
foldIntToInt8 _ = intToInt8# 255#

{-# NOINLINE foldInt8ToInt #-}
foldInt8ToInt :: (# #) -> Int#
foldInt8ToInt _ = int8ToInt# (-1#Int8)

{-# NOINLINE foldInt8ToWord8 #-}
foldInt8ToWord8 :: (# #) -> Word8#
foldInt8ToWord8 _ = int8ToWord8# (-1#Int8)

{-# NOINLINE foldInt32Lt #-}
foldInt32Lt :: (# #) -> Int#
foldInt32Lt _ = (-1#Int32) `ltInt32#` 0#Int32

{-# NOINLINE foldWord8AddWrap #-}
foldWord8AddWrap :: (# #) -> Word8#
foldWord8AddWrap _ = 255#Word8 `plusWord8#` 1#Word8

{-# NOINLINE foldWord8Not #-}
foldWord8Not :: (# #) -> Word8#
foldWord8Not _ = notWord8# 170#Word8

{-# NOINLINE foldWord16Xor #-}
foldWord16Xor :: (# #) -> Word16#
foldWord16Xor _ = 65280#Word16 `xorWord16#` 43690#Word16

{-# NOINLINE foldWord32Or #-}
foldWord32Or :: (# #) -> Word32#
foldWord32Or _ = 255#Word32 `orWord32#` 65280#Word32

{-# NOINLINE foldWord64And #-}
foldWord64And :: (# #) -> Word64#
foldWord64And _ = 18446744073709551615#Word64 `and64#` 4294967295#Word64

{-# NOINLINE foldWord8ToInt8 #-}
foldWord8ToInt8 :: (# #) -> Int8#
foldWord8ToInt8 _ = word8ToInt8# 255#Word8

{-# NOINLINE foldWordToWord16 #-}
foldWordToWord16 :: (# #) -> Word16#
foldWordToWord16 _ = wordToWord16# 65537##

{-# NOINLINE foldWord16ToWord #-}
foldWord16ToWord :: (# #) -> Word#
foldWord16ToWord _ = word16ToWord# 51966#Word16

{-# NOINLINE foldWord64Ge #-}
foldWord64Ge :: (# #) -> Int#
foldWord64Ge _ = 18446744073709551615#Word64 `geWord64#` 1#Word64

{-# NOINLINE foldAddrEqNull #-}
foldAddrEqNull :: (# #) -> Int#
foldAddrEqNull _ = nullAddr# `eqAddr#` nullAddr#

{-# NOINLINE foldAddrMinusNull #-}
foldAddrMinusNull :: (# #) -> Int#
foldAddrMinusNull _ = nullAddr# `minusAddr#` nullAddr#

{-# NOINLINE foldFloatEqNegZero #-}
foldFloatEqNegZero :: (# #) -> Int#
foldFloatEqNegZero _ = (-0.0#) `eqFloat#` 0.0#

{-# NOINLINE foldFloatLt #-}
foldFloatLt :: (# #) -> Int#
foldFloatLt _ = (-1.5#) `ltFloat#` 2.25#

{-# NOINLINE foldFloatToWord32 #-}
foldFloatToWord32 :: (# #) -> Word32#
foldFloatToWord32 _ = castFloatToWord32# 1.5#

{-# NOINLINE foldWord32ToFloat #-}
foldWord32ToFloat :: (# #) -> Float#
foldWord32ToFloat _ = castWord32ToFloat# 1069547520#Word32

{-# NOINLINE foldDoubleEqNegZero #-}
foldDoubleEqNegZero :: (# #) -> Int#
foldDoubleEqNegZero _ = (-0.0##) ==## 0.0##

{-# NOINLINE foldDoubleGe #-}
foldDoubleGe :: (# #) -> Int#
foldDoubleGe _ = 3.5## >=## (-1.25##)

{-# NOINLINE foldDoubleToWord64 #-}
foldDoubleToWord64 :: (# #) -> Word64#
foldDoubleToWord64 _ = castDoubleToWord64# (-2.5##)

{-# NOINLINE foldWord64ToDouble #-}
foldWord64ToDouble :: (# #) -> Double#
foldWord64ToDouble _ = castWord64ToDouble# 13836180197253152768#Word64

-- ---------------------------------------------------------------------------
-- Negative-control bindings (partial, unchecked, or hardware-dependent ops)
-- ---------------------------------------------------------------------------

{-# NOINLINE negQuotInt #-}
negQuotInt :: Int# -> Int# -> Int#
negQuotInt x y = x `quotInt#` y

{-# NOINLINE negRemInt #-}
negRemInt :: Int# -> Int# -> Int#
negRemInt x y = x `remInt#` y

{-# NOINLINE negQuotWord #-}
negQuotWord :: Word# -> Word# -> Word#
negQuotWord x y = x `quotWord#` y

{-# NOINLINE negRemWord #-}
negRemWord :: Word# -> Word# -> Word#
negRemWord x y = x `remWord#` y

{-# NOINLINE negQuotInt8 #-}
negQuotInt8 :: Int8# -> Int8# -> Int8#
negQuotInt8 x y = x `quotInt8#` y

{-# NOINLINE negRemAddr #-}
negRemAddr :: Addr# -> Int# -> Int#
negRemAddr p n = p `remAddr#` n

{-# NOINLINE negChr #-}
negChr :: Int# -> Char#
negChr n = chr# n

{-# NOINLINE negShiftInt #-}
negShiftInt :: Int# -> Int# -> Int#
negShiftInt x n = x `uncheckedIShiftL#` n

{-# NOINLINE negShiftWord #-}
negShiftWord :: Word# -> Int# -> Word#
negShiftWord x n = x `uncheckedShiftL#` n

{-# NOINLINE negShiftWord32 #-}
negShiftWord32 :: Word32# -> Int# -> Word32#
negShiftWord32 x n = x `uncheckedShiftRLWord32#` n

{-# NOINLINE negShiftInt16 #-}
negShiftInt16 :: Int16# -> Int# -> Int16#
negShiftInt16 x n = x `uncheckedShiftLInt16#` n

{-# NOINLINE negFloatAdd #-}
negFloatAdd :: Float# -> Float# -> Float#
negFloatAdd x y = x `plusFloat#` y

{-# NOINLINE negDoubleAdd #-}
negDoubleAdd :: Double# -> Double# -> Double#
negDoubleAdd x y = x +## y

{-# NOINLINE negDoubleNeg #-}
negDoubleNeg :: Double# -> Double#
negDoubleNeg x = negateDouble# x

{-# NOINLINE negAddrToInt #-}
negAddrToInt :: Addr# -> Int#
negAddrToInt p = addr2Int# p

{-# LANGUAGE DependentTypes #-}

-- | Decode one bounded rank in the HOL query grammar.
module Rank (
    Digit (..),
    RankBits (..),
    Query (..),
    Field (..),
    decodeRank,
    observeRank,
) where

-- | A choice among six alternatives in grammar order.
data Digit = D0 | D1 | D2 | D3 | D4 | D5

-- | A raw unsigned rank. The most significant bit comes first.
data RankBits = RankBits Bool Bool Bool Bool Bool Bool Bool Bool

-- | The three chosen alternatives, or an out-of-range rank.
data Query = Outside | Query Digit Digit Digit

-- | One Boolean readout of the decoded query.
data Field = Admitted | W1 | W0 | L2 | L1 | L0 | R2 | R1 | R0

-- | Quotient bit and remainder after one division step.
data Step = Step Bool Digit

-- | Divide two times the old remainder plus the next bit by six.
step :: Digit -> Bool -> Step
step D0 False = Step False D0
step D0 True = Step False D1
step D1 False = Step False D2
step D1 True = Step False D3
step D2 False = Step False D4
step D2 True = Step False D5
step D3 False = Step True D0
step D3 True = Step True D1
step D4 False = Step True D2
step D4 True = Step True D3
step D5 False = Step True D4
step D5 True = Step True D5

-- | Unrank body first, then its witness. The body rank has radix six.
decodeRank :: RankBits -> Query
decodeRank (RankBits a b c d e f g h) =
    case step D0 a of
        Step _ r1 -> case step r1 b of
            Step _ r2 -> case step r2 c of
                Step True _ -> Outside
                Step False r3 -> case step r3 d of
                    Step hi r4 -> case step r4 e of
                        Step mid r5 -> case step r5 f of
                            Step lo r6 -> select hi mid lo r6
  where
    witness False False = D0
    witness False True = D1
    witness True False = D2
    witness True True = D3
    select False False False = Query (witness g h) D0
    select False False True = Query (witness g h) D1
    select False True False = Query (witness g h) D2
    select False True True = Query (witness g h) D3
    select True False False = Query (witness g h) D4
    select True False True = Query (witness g h) D5
    select True True _ = \_ -> Outside

-- | Read the most significant digit bit.
highBit :: Digit -> Bool
highBit D4 = True
highBit D5 = True
highBit _ = False

-- | Read the middle digit bit.
middleBit :: Digit -> Bool
middleBit D2 = True
middleBit D3 = True
middleBit _ = False

-- | Read the least significant digit bit.
lowBit :: Digit -> Bool
lowBit D1 = True
lowBit D3 = True
lowBit D5 = True
lowBit _ = False

-- | Read admission or one coordinate bit from the raw rank.
observeRank :: Field -> RankBits -> Bool
observeRank field bits = case decodeRank bits of
    Outside -> False
    Query w l r -> case field of
        Admitted -> True
        W1 -> middleBit w
        W0 -> lowBit w
        L2 -> highBit l
        L1 -> middleBit l
        L0 -> lowBit l
        R2 -> highBit r
        R1 -> middleBit r
        R0 -> lowBit r

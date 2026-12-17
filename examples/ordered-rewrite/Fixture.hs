-- | The 32 FIFO occurrences from lists-kbo-5 and the nine control sides.
module Fixture (Tree (..), samples) where

-- | Constructor tree in the schema used by the replay.
data Tree = Tree String [Tree] deriving (Eq, Show)

-- | Encode a natural number.
nat :: Int -> Tree
nat n = foldr (\_ x -> Tree "S" [x]) (Tree "Z" []) [1 .. n]

-- | Apply list concatenation.
append :: Tree -> Tree -> Tree
append a b = Tree "Append" [a, b]

-- | Extend a substitution.
bind :: Tree -> Tree -> Tree -> Tree
bind a b c = Tree "Bind" [a, b, c]

-- | Add an event to a trace.
consEvent :: Tree -> Tree -> Tree
consEvent a b = Tree "Then" [a, b]

-- | Pair a normal form with its trace.
done :: Tree -> Tree -> Tree
done a b = Tree "Done" [a, b]

-- | The empty substitution.
empty :: Tree
empty = Tree "Empty" []

-- | The end of a rule list.
end :: Tree
end = Tree "End" []

-- | Record one expected reduction.
event :: Tree -> Tree -> Tree -> Tree -> Tree
event a b c d = Tree "Event" [a, b, c, d]

-- | The observation for insufficient fuel.
exhausted :: Tree
exhausted = Tree "Exhausted" []

-- | The observation for an unbound variable.
invalidRule :: Tree
invalidRule = Tree "InvalidRule" []

-- | Enter the left operand.
leftArg :: Tree -> Tree
leftArg a = Tree "LeftArg" [a]

-- | Add a rule to the front of a snapshot.
next :: Tree -> Tree -> Tree
next a b = Tree "Next" [a, b]

-- | The empty list term.
nil :: Tree
nil = Tree "Nil" []

-- | Apply list reversal.
rev :: Tree -> Tree
rev a = Tree "Rev" [a]

-- | Enter the right operand.
rightArg :: Tree -> Tree
rightArg a = Tree "RightArg" [a]

-- | The root position.
root :: Tree
root = Tree "Root" []

-- | Record the rule number and its templates.
rule :: Tree -> Tree -> Tree -> Tree
rule a b c = Tree "Rule" [a, b, c]

-- | The end of the trace.
stop :: Tree
stop = Tree "Stop" []

-- | Enter the operand of reverse.
underRev :: Tree -> Tree
underRev a = Tree "UnderRev" [a]

-- | Build a list variable.
var :: Tree -> Tree
var a = Tree "Var" [a]

-- | First five rules in priority order.
fiveRules :: Tree
fiveRules = next (rule (nat 5) (rev (append (var (nat 0)) (rev (var (nat 1))))) (append (var (nat 1)) (rev (var (nat 0))))) (next (rule (nat 4) (append nil (var (nat 0))) (var (nat 0))) (next (rule (nat 3) (append (var (nat 0)) nil) (var (nat 0))) (next (rule (nat 2) (rev (rev (var (nat 0)))) (var (nat 0))) (next (rule (nat 1) (rev nil) nil) end))))

-- | Include the first new rule.
sixRules :: Tree
sixRules = next (rule (nat 6) (append (rev (var (nat 0))) (rev (var (nat 1)))) (rev (append (var (nat 1)) (var (nat 0))))) fiveRules

-- | Include both new rules.
sevenRules :: Tree
sevenRules = next (rule (nat 7) (rev (append (rev (var (nat 0))) (var (nat 1)))) (append (rev (var (nat 1))) (var (nat 0)))) sixRules

-- | Match with an unbound variable on the right.
unboundRule :: Tree
unboundRule = next (rule (nat 1) (rev (var (nat 0))) (var (nat 1))) end

-- | Each row contains an identifier, the three input trees and a complete result.
samples :: [(String, [Tree], Tree)]
samples =
    [ ("0-5-L", [nat 16, fiveRules, (append (var (nat 0)) (rev nil))], (done (var (nat 0)) (consEvent (event (nat 1) (rightArg root) empty (append (var (nat 0)) nil)) (consEvent (event (nat 3) root (bind (nat 0) (var (nat 0)) empty) (var (nat 0))) stop))))
    , ("0-5-R", [nat 16, fiveRules, (rev (rev (var (nat 0))))], (done (var (nat 0)) (consEvent (event (nat 2) root (bind (nat 0) (var (nat 0)) empty) (var (nat 0))) stop)))
    , ("1-5-L", [nat 16, fiveRules, (append (var (nat 0)) (rev (var (nat 1))))], (done (append (var (nat 0)) (rev (var (nat 1)))) stop))
    , ("1-5-R", [nat 16, fiveRules, (append (var (nat 0)) (rev (var (nat 1))))], (done (append (var (nat 0)) (rev (var (nat 1)))) stop))
    , ("2-5-L", [nat 16, fiveRules, (append (append (var (nat 0)) (rev (var (nat 1)))) (rev (var (nat 2))))], (done (append (append (var (nat 0)) (rev (var (nat 1)))) (rev (var (nat 2)))) stop))
    , ("2-5-R", [nat 16, fiveRules, (rev (append (var (nat 2)) (append (var (nat 1)) (rev (var (nat 0))))))], (done (rev (append (var (nat 2)) (append (var (nat 1)) (rev (var (nat 0)))))) stop))
    , ("3-5-L", [nat 16, fiveRules, (append (var (nat 0)) (rev (var (nat 1))))], (done (append (var (nat 0)) (rev (var (nat 1)))) stop))
    , ("3-5-R", [nat 16, fiveRules, (append (var (nat 0)) (rev (var (nat 1))))], (done (append (var (nat 0)) (rev (var (nat 1)))) stop))
    , ("4-5-L", [nat 16, fiveRules, (append (append (var (nat 0)) (rev (var (nat 1)))) (rev (var (nat 2))))], (done (append (append (var (nat 0)) (rev (var (nat 1)))) (rev (var (nat 2)))) stop))
    , ("4-5-R", [nat 16, fiveRules, (rev (append (var (nat 2)) (append (var (nat 1)) (rev (var (nat 0))))))], (done (rev (append (var (nat 2)) (append (var (nat 1)) (rev (var (nat 0)))))) stop))
    , ("5-5-L", [nat 16, fiveRules, (append (rev (var (nat 0))) (rev (var (nat 1))))], (done (append (rev (var (nat 0))) (rev (var (nat 1)))) stop))
    , ("5-5-R", [nat 16, fiveRules, (rev (append (var (nat 1)) (var (nat 0))))], (done (rev (append (var (nat 1)) (var (nat 0)))) stop))
    , ("6-6-L", [nat 16, sixRules, (append (var (nat 0)) (rev (var (nat 1))))], (done (append (var (nat 0)) (rev (var (nat 1)))) stop))
    , ("6-6-R", [nat 16, sixRules, (rev (append (var (nat 1)) (rev (var (nat 0)))))], (done (append (var (nat 0)) (rev (var (nat 1)))) (consEvent (event (nat 5) root (bind (nat 1) (var (nat 0)) (bind (nat 0) (var (nat 1)) empty)) (append (var (nat 0)) (rev (var (nat 1))))) stop)))
    , ("7-6-L", [nat 16, sixRules, (append nil (rev (var (nat 0))))], (done (rev (var (nat 0))) (consEvent (event (nat 4) root (bind (nat 0) (rev (var (nat 0))) empty) (rev (var (nat 0)))) stop)))
    , ("7-6-R", [nat 16, sixRules, (rev (append (var (nat 0)) nil))], (done (rev (var (nat 0))) (consEvent (event (nat 3) (underRev root) (bind (nat 0) (var (nat 0)) empty) (rev (var (nat 0)))) stop)))
    , ("8-6-L", [nat 16, sixRules, (rev (append (var (nat 0)) (var (nat 1))))], (done (rev (append (var (nat 0)) (var (nat 1)))) stop))
    , ("8-6-R", [nat 16, sixRules, (rev (append (var (nat 0)) (var (nat 1))))], (done (rev (append (var (nat 0)) (var (nat 1)))) stop))
    , ("9-6-L", [nat 16, sixRules, (rev (append (var (nat 0)) (var (nat 1))))], (done (rev (append (var (nat 0)) (var (nat 1)))) stop))
    , ("9-6-R", [nat 16, sixRules, (rev (append (var (nat 0)) (var (nat 1))))], (done (rev (append (var (nat 0)) (var (nat 1)))) stop))
    , ("10-6-L", [nat 16, sixRules, (rev (append (var (nat 0)) (append (var (nat 1)) (rev (var (nat 2))))))], (done (rev (append (var (nat 0)) (append (var (nat 1)) (rev (var (nat 2)))))) stop))
    , ("10-6-R", [nat 16, sixRules, (append (append (var (nat 2)) (rev (var (nat 1)))) (rev (var (nat 0))))], (done (append (append (var (nat 2)) (rev (var (nat 1)))) (rev (var (nat 0)))) stop))
    , ("11-6-L", [nat 16, sixRules, (rev (append (append (var (nat 0)) (rev (var (nat 1)))) (var (nat 2))))], (done (rev (append (append (var (nat 0)) (rev (var (nat 1)))) (var (nat 2)))) stop))
    , ("11-6-R", [nat 16, sixRules, (append (rev (var (nat 2))) (append (var (nat 1)) (rev (var (nat 0)))))], (done (append (rev (var (nat 2))) (append (var (nat 1)) (rev (var (nat 0))))) stop))
    , ("12-6-L", [nat 16, sixRules, (append (var (nat 0)) (rev (rev (var (nat 1)))))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) (rightArg root) (bind (nat 0) (var (nat 1)) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("12-6-R", [nat 16, sixRules, (rev (rev (append (var (nat 0)) (var (nat 1)))))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) root (bind (nat 0) (append (var (nat 0)) (var (nat 1))) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("13-6-L", [nat 16, sixRules, (rev (append (var (nat 0)) (rev (var (nat 1)))))], (done (append (var (nat 1)) (rev (var (nat 0)))) (consEvent (event (nat 5) root (bind (nat 1) (var (nat 1)) (bind (nat 0) (var (nat 0)) empty)) (append (var (nat 1)) (rev (var (nat 0))))) stop)))
    , ("13-6-R", [nat 16, sixRules, (append (var (nat 1)) (rev (var (nat 0))))], (done (append (var (nat 1)) (rev (var (nat 0)))) stop))
    , ("14-6-L", [nat 16, sixRules, (rev (append (rev (var (nat 0))) (var (nat 1))))], (done (rev (append (rev (var (nat 0))) (var (nat 1)))) stop))
    , ("14-6-R", [nat 16, sixRules, (append (rev (var (nat 1))) (var (nat 0)))], (done (append (rev (var (nat 1))) (var (nat 0))) stop))
    , ("15-7-L", [nat 16, sevenRules, (rev (append (var (nat 0)) nil))], (done (rev (var (nat 0))) (consEvent (event (nat 3) (underRev root) (bind (nat 0) (var (nat 0)) empty) (rev (var (nat 0)))) stop)))
    , ("15-7-R", [nat 16, sevenRules, (append nil (rev (var (nat 0))))], (done (rev (var (nat 0))) (consEvent (event (nat 4) root (bind (nat 0) (rev (var (nat 0))) empty) (rev (var (nat 0)))) stop)))
    , ("16-7-L", [nat 16, sevenRules, (rev (append nil (var (nat 0))))], (done (rev (var (nat 0))) (consEvent (event (nat 4) (underRev root) (bind (nat 0) (var (nat 0)) empty) (rev (var (nat 0)))) stop)))
    , ("16-7-R", [nat 16, sevenRules, (append (rev (var (nat 0))) nil)], (done (rev (var (nat 0))) (consEvent (event (nat 3) root (bind (nat 0) (rev (var (nat 0))) empty) (rev (var (nat 0)))) stop)))
    , ("17-7-L", [nat 16, sevenRules, (append (rev (rev (var (nat 0)))) (var (nat 1)))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) (leftArg root) (bind (nat 0) (var (nat 0)) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("17-7-R", [nat 16, sevenRules, (rev (rev (append (var (nat 0)) (var (nat 1)))))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) root (bind (nat 0) (append (var (nat 0)) (var (nat 1))) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("18-7-L", [nat 16, sevenRules, (rev (append (var (nat 0)) (append (rev (var (nat 1))) (var (nat 2)))))], (done (rev (append (var (nat 0)) (append (rev (var (nat 1))) (var (nat 2))))) stop))
    , ("18-7-R", [nat 16, sevenRules, (append (append (rev (var (nat 2))) (var (nat 1))) (rev (var (nat 0))))], (done (append (append (rev (var (nat 2))) (var (nat 1))) (rev (var (nat 0)))) stop))
    , ("19-7-L", [nat 16, sevenRules, (rev (append (append (rev (var (nat 0))) (var (nat 1))) (var (nat 2))))], (done (rev (append (append (rev (var (nat 0))) (var (nat 1))) (var (nat 2)))) stop))
    , ("19-7-R", [nat 16, sevenRules, (append (rev (var (nat 2))) (append (rev (var (nat 1))) (var (nat 0))))], (done (append (rev (var (nat 2))) (append (rev (var (nat 1))) (var (nat 0)))) stop))
    , ("20-7-L", [nat 16, sevenRules, (append (rev nil) (var (nat 0)))], (done (var (nat 0)) (consEvent (event (nat 1) (leftArg root) empty (append nil (var (nat 0)))) (consEvent (event (nat 4) root (bind (nat 0) (var (nat 0)) empty) (var (nat 0))) stop))))
    , ("20-7-R", [nat 16, sevenRules, (rev (rev (var (nat 0))))], (done (var (nat 0)) (consEvent (event (nat 2) root (bind (nat 0) (var (nat 0)) empty) (var (nat 0))) stop)))
    , ("21-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (var (nat 1)))], (done (append (rev (var (nat 0))) (var (nat 1))) stop))
    , ("21-7-R", [nat 16, sevenRules, (append (rev (var (nat 0))) (var (nat 1)))], (done (append (rev (var (nat 0))) (var (nat 1))) stop))
    , ("22-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (append (rev (var (nat 1))) (var (nat 2))))], (done (append (rev (var (nat 0))) (append (rev (var (nat 1))) (var (nat 2)))) stop))
    , ("22-7-R", [nat 16, sevenRules, (rev (append (append (rev (var (nat 2))) (var (nat 1))) (var (nat 0))))], (done (rev (append (append (rev (var (nat 2))) (var (nat 1))) (var (nat 0)))) stop))
    , ("23-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (var (nat 1)))], (done (append (rev (var (nat 0))) (var (nat 1))) stop))
    , ("23-7-R", [nat 16, sevenRules, (append (rev (var (nat 0))) (var (nat 1)))], (done (append (rev (var (nat 0))) (var (nat 1))) stop))
    , ("24-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (append (rev (var (nat 1))) (var (nat 2))))], (done (append (rev (var (nat 0))) (append (rev (var (nat 1))) (var (nat 2)))) stop))
    , ("24-7-R", [nat 16, sevenRules, (rev (append (append (rev (var (nat 2))) (var (nat 1))) (var (nat 0))))], (done (rev (append (append (rev (var (nat 2))) (var (nat 1))) (var (nat 0)))) stop))
    , ("25-7-L", [nat 16, sevenRules, (append (rev (rev (var (nat 0)))) (var (nat 1)))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) (leftArg root) (bind (nat 0) (var (nat 0)) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("25-7-R", [nat 16, sevenRules, (append (var (nat 0)) (rev (rev (var (nat 1)))))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) (rightArg root) (bind (nat 0) (var (nat 1)) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("26-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (append (var (nat 1)) (rev (var (nat 2)))))], (done (append (rev (var (nat 0))) (append (var (nat 1)) (rev (var (nat 2))))) stop))
    , ("26-7-R", [nat 16, sevenRules, (rev (append (append (var (nat 2)) (rev (var (nat 1)))) (var (nat 0))))], (done (rev (append (append (var (nat 2)) (rev (var (nat 1)))) (var (nat 0)))) stop))
    , ("27-7-L", [nat 16, sevenRules, (append (var (nat 0)) (rev (rev (var (nat 1)))))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) (rightArg root) (bind (nat 0) (var (nat 1)) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("27-7-R", [nat 16, sevenRules, (append (rev (rev (var (nat 0)))) (var (nat 1)))], (done (append (var (nat 0)) (var (nat 1))) (consEvent (event (nat 2) (leftArg root) (bind (nat 0) (var (nat 0)) empty) (append (var (nat 0)) (var (nat 1)))) stop)))
    , ("28-7-L", [nat 16, sevenRules, (append (append (rev (var (nat 0))) (var (nat 1))) (rev (var (nat 2))))], (done (append (append (rev (var (nat 0))) (var (nat 1))) (rev (var (nat 2)))) stop))
    , ("28-7-R", [nat 16, sevenRules, (rev (append (var (nat 2)) (append (rev (var (nat 1))) (var (nat 0)))))], (done (rev (append (var (nat 2)) (append (rev (var (nat 1))) (var (nat 0))))) stop))
    , ("29-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (rev (var (nat 1))))], (done (rev (append (var (nat 1)) (var (nat 0)))) (consEvent (event (nat 6) root (bind (nat 1) (var (nat 1)) (bind (nat 0) (var (nat 0)) empty)) (rev (append (var (nat 1)) (var (nat 0))))) stop)))
    , ("29-7-R", [nat 16, sevenRules, (rev (append (var (nat 1)) (var (nat 0))))], (done (rev (append (var (nat 1)) (var (nat 0)))) stop))
    , ("30-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) (var (nat 1)))], (done (append (rev (var (nat 0))) (var (nat 1))) stop))
    , ("30-7-R", [nat 16, sevenRules, (rev (append (rev (var (nat 1))) (var (nat 0))))], (done (append (rev (var (nat 0))) (var (nat 1))) (consEvent (event (nat 7) root (bind (nat 1) (var (nat 0)) (bind (nat 0) (var (nat 1)) empty)) (append (rev (var (nat 0))) (var (nat 1)))) stop)))
    , ("31-7-L", [nat 16, sevenRules, (append (rev (var (nat 0))) nil)], (done (rev (var (nat 0))) (consEvent (event (nat 3) root (bind (nat 0) (rev (var (nat 0))) empty) (rev (var (nat 0)))) stop)))
    , ("31-7-R", [nat 16, sevenRules, (rev (append nil (var (nat 0))))], (done (rev (var (nat 0))) (consEvent (event (nat 4) (underRev root) (bind (nat 0) (var (nat 0)) empty) (rev (var (nat 0)))) stop)))
    , ("29-5-L", [nat 8, fiveRules, (append (rev (var (nat 0))) (rev (var (nat 1))))], (done (append (rev (var (nat 0))) (rev (var (nat 1)))) stop))
    , ("29-5-R", [nat 8, fiveRules, (rev (append (var (nat 1)) (var (nat 0))))], (done (rev (append (var (nat 1)) (var (nat 0)))) stop))
    , ("29-6-L", [nat 8, sixRules, (append (rev (var (nat 0))) (rev (var (nat 1))))], (done (rev (append (var (nat 1)) (var (nat 0)))) (consEvent (event (nat 6) root (bind (nat 1) (var (nat 1)) (bind (nat 0) (var (nat 0)) empty)) (rev (append (var (nat 1)) (var (nat 0))))) stop)))
    , ("29-6-R", [nat 8, sixRules, (rev (append (var (nat 1)) (var (nat 0))))], (done (rev (append (var (nat 1)) (var (nat 0)))) stop))
    , ("30-6-L", [nat 8, sixRules, (append (rev (var (nat 0))) (var (nat 1)))], (done (append (rev (var (nat 0))) (var (nat 1))) stop))
    , ("30-6-R", [nat 8, sixRules, (rev (append (rev (var (nat 1))) (var (nat 0))))], (done (rev (append (rev (var (nat 1))) (var (nat 0)))) stop))
    , ("priority-overlap", [nat 8, sevenRules, (rev (append (rev (var (nat 0))) (rev (var (nat 1)))))], (done (append (var (nat 1)) (var (nat 0))) (consEvent (event (nat 7) root (bind (nat 1) (rev (var (nat 1))) (bind (nat 0) (var (nat 0)) empty)) (append (rev (rev (var (nat 1)))) (var (nat 0)))) (consEvent (event (nat 2) (leftArg root) (bind (nat 0) (var (nat 1)) empty) (append (var (nat 1)) (var (nat 0)))) stop))))
    , ("fuel-zero", [nat 0, sevenRules, (rev (append (rev (var (nat 0))) (rev (var (nat 1)))))], exhausted)
    , ("unbound-rhs", [nat 8, unboundRule, (rev (var (nat 0)))], invalidRule)
    ]

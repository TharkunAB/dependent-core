{-# LANGUAGE DependentTypes #-}

module Ordered where

-- | Unary index or rewrite budget.
data Nat = Z | S Nat deriving (Read, Show)

-- | Saturated list expression with rigid variables.
data Term = Nil | Var Nat | Rev Term | Append Term Term deriving (Read, Show)

-- | Substitution for a rule pattern.
data Bindings = Empty | Bind Nat Term Bindings deriving (Show)

-- | A numbered rule with left and right templates.
data Rule = Rule Nat Term Term deriving (Read, Show)

-- | Search order for one immutable snapshot.
data Rules = End | Next Rule Rules deriving (Read, Show)

-- | Location of a matched subterm.
data Path = Root | UnderRev Path | LeftArg Path | RightArg Path deriving (Show)

-- | Report the chosen rule, location, substitution and full reduct.
data Event = Event Nat Path Bindings Term deriving (Show)

-- | Ordered sequence of rewrites.
data Events = Stop | Then Event Events deriving (Show)

-- | Distinguish a normal form from exhaustion and malformed rules.
data Result = Done Term Events | Exhausted | InvalidRule deriving (Show)

-- | Failure or an extended substitution.
data Matched = NoMatch | Matches Bindings

-- | Lookup result for a pattern variable.
data Found = Absent | Bound Term

-- | Result of instantiating the right side of a rule.
data Built = Unbound | Built Term

-- | One search result before charging a step.
data Rewrite = NoStep | Step Event | Invalid

-- | Compare unary indices.
sameNat :: Nat -> Nat -> Bool
sameNat Z Z = True
sameNat (S a) (S b) = sameNat a b
sameNat _ _ = False

-- | Compare terms structurally.
sameTerm :: Term -> Term -> Bool
sameTerm Nil Nil = True
sameTerm (Var a) (Var b) = sameNat a b
sameTerm (Rev a) (Rev b) = sameTerm a b
sameTerm (Append a b) (Append c d) = andThen (sameTerm a c) (sameTerm b d)
sameTerm _ _ = False

-- | Leave the right test lazy if the left test fails.
andThen :: Bool -> Bool -> Bool
andThen False _ = False
andThen True p = p

-- | Find a prior variable binding.
findVar :: Nat -> Bindings -> Found
findVar _ Empty = Absent
findVar key (Bind k value rest) = case sameNat key k of
    True -> Bound value
    False -> findVar key rest

-- | Extend a substitution while checking repeated variables.
match :: Term -> Term -> Bindings -> Matched
match (Var key) term env = case findVar key env of
    Absent -> Matches (Bind key term env)
    Bound old -> case sameTerm old term of
        True -> Matches env
        False -> NoMatch
match Nil Nil env = Matches env
match (Rev a) (Rev b) env = match a b env
match (Append a b) (Append c d) env = case match a c env of
    NoMatch -> NoMatch
    Matches env' -> match b d env'
match _ _ _ = NoMatch

-- | Instantiate a right side or reject an unbound variable.
build :: Term -> Bindings -> Built
build Nil _ = Built Nil
build (Var key) env = case findVar key env of
    Absent -> Unbound
    Bound term -> Built term
build (Rev p) env = case build p env of
    Unbound -> Unbound
    Built p' -> Built (Rev p')
build (Append p q) env = case build p env of
    Unbound -> Unbound
    Built p' -> case build q env of
        Unbound -> Unbound
        Built q' -> Built (Append p' q')

-- | Select the first matching rule.
atRoot :: Rules -> Term -> Rewrite
atRoot End _ = NoStep
atRoot (Next (Rule n pat rhs) rules) term = case match pat term Empty of
    NoMatch -> atRoot rules term
    Matches env -> case build rhs env of
        Unbound -> Invalid
        Built replacement -> Step (Event n Root env replacement)

-- | Search the root before descending left to right.
under :: Rules -> Term -> Rewrite
under rules term = case atRoot rules term of
    Invalid -> Invalid
    Step hit -> Step hit
    NoStep -> case term of
        Nil -> NoStep
        Var _ -> NoStep
        Rev x -> case under rules x of
            Invalid -> Invalid
            NoStep -> NoStep
            Step (Event n path env result) -> Step (Event n (UnderRev path) env (Rev result))
        Append x y -> case under rules x of
            Invalid -> Invalid
            Step (Event n path env result) -> Step (Event n (LeftArg path) env (Append result y))
            NoStep -> case under rules y of
                Invalid -> Invalid
                NoStep -> NoStep
                Step (Event n path env result) -> Step (Event n (RightArg path) env (Append x result))

-- | Add a witness only to a successful normalization.
prepend :: Event -> Result -> Result
prepend _ Exhausted = Exhausted
prepend _ InvalidRule = InvalidRule
prepend event (Done term events) = Done term (Then event events)

-- | Return the stock-order normal form with witnesses for every step.
normalize :: Nat -> Rules -> Term -> Result
normalize fuel rules term = case under rules term of
    Invalid -> InvalidRule
    NoStep -> Done term Stop
    Step event@(Event _ _ _ reduct) -> case fuel of
        Z -> Exhausted
        S fuel' -> prepend event (normalize fuel' rules reduct)

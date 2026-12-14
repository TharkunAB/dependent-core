{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Intern the names in a complete portable registry for canonical comparison.
module DHCoreHost.FamilyRegistry.Code (registryCode) where

import qualified DHCoreHost.FamilyRegistry as R
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

data Field = Number !Int | Key !R.NameKey

{- | Return the exact name table and the tagged registry spine. Each
variable-length group has its length before its contents. Compare the
name table before comparing spines across captures.
-}
registryCode :: R.Registry -> Either String ([R.NameKey], [Int])
registryCode registry = do
    let fields = encodeRegistry registry
        names = Set.toAscList (Set.fromList [key | Key key <- fields])
        indices = Map.fromList (zip names [0 ..])
        resolve (Number n) = pure n
        resolve (Key key) = maybe (Left "name not in registry code table") Right (Map.lookup key indices)
    code <- traverse resolve fields
    pure (names, code)

encodeRegistry :: R.Registry -> [Field]
encodeRegistry (R.Registry name R.Open kind roles rows) =
    [Number 1, Key name, Number 0]
        ++ encodeType kind
        ++ vector (pure . encodeRole) roles
        ++ vector encodeRow rows

encodeRow :: R.Row -> [Field]
encodeRow (R.Row name captures lhs rhs) =
    Key name : vector encodeCapture captures ++ vector encodeType lhs ++ encodeType rhs

encodeCapture :: R.Capture -> [Field]
encodeCapture (R.Capture role kind) = encodeRole role : encodeType kind

encodeRole :: R.Role -> Field
encodeRole R.Nominal = Number 0
encodeRole R.Representational = Number 1
encodeRole R.Phantom = Number 2

encodeType :: R.RegistryType -> [Field]
encodeType ty = case ty of
    R.Bound i -> [Number 0, Number i]
    R.Head name args -> Number 1 : Key name : vector encodeType args
    R.App fun arg -> Number 2 : encodeType fun ++ encodeType arg
    R.Forall quant matchability kind body -> Number 3 : encodeQuantifier quant : concatMap encodeType [matchability, kind, body]
    R.Fun flag matchability multiplicity domain result -> Number 4 : encodeArrow flag : concatMap encodeType [matchability, multiplicity, domain, result]
    R.Lifted -> [Number 5]
    R.Constraint -> [Number 6]
    R.Cast body co -> Number 7 : encodeType body ++ encodeCo co
    R.CoercionArg co -> Number 8 : encodeCo co
    R.TermVar i -> [Number 9, Number i]
    R.TermApp headRef arg -> Number 10 : encodeTermHead headRef ++ encodeType arg
    R.DepFun quant dom res -> Number 11 : encodeQuantifier quant : encodeType dom ++ encodeType res
    R.Exists isExplicit kind body -> Number 12 : Number (if isExplicit then 1 else 0) : encodeType kind ++ encodeType body

encodeTermHead :: R.TermHead -> [Field]
encodeTermHead (R.TermLocal i) = [Number 0, Number i]
encodeTermHead (R.TermGlobal key) = [Number 1, Key key]

encodeCo :: R.RegistryCo -> [Field]
encodeCo co = case co of
    R.CoRefl ty -> Number 0 : encodeType ty
    R.CoGRefl role ty mCo -> Number 1 : encodeRole role : encodeType ty ++ encodeMaybeCo mCo
    R.CoTyConApp role key args -> Number 2 : encodeRole role : Key key : vector encodeCo args
    R.CoApp f x -> Number 3 : encodeCo f ++ encodeCo x
    R.CoFun role afl afr ma mult arg res ->
        Number 4 : encodeRole role : encodeArrow afl : encodeArrow afr : concatMap encodeCo [ma, mult, arg, res]
    R.CoForAll visL visR kind ma mKindCo body ->
        Number 5 : encodeQuantifier visL : encodeQuantifier visR : encodeType kind ++ encodeCo ma ++ encodeMaybeCo mKindCo ++ encodeCo body
    R.CoDepFun visL visR domTy mDomCo body ->
        Number 6 : encodeQuantifier visL : encodeQuantifier visR : encodeType domTy ++ encodeMaybeCo mDomCo ++ encodeCo body
    R.CoAxiom ax args -> Number 7 : encodeAxiomRef ax ++ vector encodeCo args
    R.CoSym inner -> Number 8 : encodeCo inner
    R.CoTrans l r -> Number 9 : encodeCo l ++ encodeCo r
    R.CoSel sel inner -> Number 10 : encodeCoSelector sel ++ encodeCo inner
    R.CoLR side inner -> Number 11 : encodeCoSide side : encodeCo inner
    R.CoInst inner arg -> Number 12 : encodeCo inner ++ encodeCo arg
    R.CoKind inner -> Number 13 : encodeCo inner
    R.CoSub inner -> Number 14 : encodeCo inner
    R.CoVar i -> [Number 15, Number i]
    R.CoTermApp headRef arg -> Number 16 : encodeTermHead headRef ++ encodeCo arg

encodeMaybeCo :: Maybe R.RegistryCo -> [Field]
encodeMaybeCo Nothing = [Number 0]
encodeMaybeCo (Just co) = Number 1 : encodeCo co

encodeAxiomRef :: R.CoAxiomRef -> [Field]
encodeAxiomRef (R.AxiomUnbranched key) = [Number 0, Key key]
encodeAxiomRef (R.AxiomBranched key idx) = [Number 1, Key key, Number idx]

encodeCoSelector :: R.CoSelector -> [Field]
encodeCoSelector (R.SelectTyCon idx role) = [Number 0, Number idx, encodeRole role]
encodeCoSelector R.SelectFunMatch = [Number 1]
encodeCoSelector R.SelectFunMult = [Number 2]
encodeCoSelector R.SelectFunArg = [Number 3]
encodeCoSelector R.SelectFunRes = [Number 4]
encodeCoSelector R.SelectForAllMatch = [Number 5]
encodeCoSelector R.SelectForAllKind = [Number 6]

encodeCoSide :: R.CoSide -> Field
encodeCoSide R.SideLeft = Number 0
encodeCoSide R.SideRight = Number 1

encodeQuantifier :: R.Quantifier -> Field
encodeQuantifier R.RequiredProgrammatic = Number 0
encodeQuantifier R.SpecifiedProgrammatic = Number 1
encodeQuantifier R.InferredProgrammatic = Number 2
encodeQuantifier R.RequiredLogical = Number 3
encodeQuantifier R.SpecifiedLogical = Number 4
encodeQuantifier R.InferredLogical = Number 5

encodeArrow :: R.Arrow -> Field
encodeArrow R.TypeToType = Number 0
encodeArrow R.TypeToConstraint = Number 1
encodeArrow R.ConstraintToType = Number 2
encodeArrow R.ConstraintToConstraint = Number 3
encodeArrow R.LogicalArrow = Number 4

vector :: (a -> [Field]) -> [a] -> [Field]
vector encode values = Number (length values) : concatMap encode values

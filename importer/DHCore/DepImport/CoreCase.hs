{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Recognition and specialization of case and join shapes in GHC Core.
module DHCore.DepImport.CoreCase (
    CaseApartness (..),
    closedEnumTagComparison,
    completeRepeatedCases,
    eqSides,
    exactNominalCaseCo,
    findAlt,
    indexedFailureJoin,
    isUnitToken,
    isWiredCaseFailure,
    ordinaryCaseValue,
    ordinaryFailureCase,
    payloadTagGuard,
    retainedTele,
    specialiseCaseDefault,
    specialiseUnitJoin,
    stripUnitJumps,
    unitJoin,
    varUsedInTypes,
    wiredTagOp,
) where

import Control.Applicative ((<|>))
import Control.Monad (forM, guard, zipWithM)
import DHCore.Dep.Syntax (Co, Ty)
import Data.List (find, nub)
import Data.Maybe (catMaybes, isJust, listToMaybe)
import GHC.Builtin.PrimOps (PrimOp (DataToTagLargeOp, DataToTagSmallOp, IntEqOp, IntNeOp, TagToEnumOp))
import GHC.Builtin.PrimOps.Ids (primOpId)
import GHC.Builtin.WiredIn.Prim (intPrimTy)
import GHC.Builtin.WiredIn.Types (boolTy, falseDataCon, liftedDataConTy, liftedRepTy, trueDataCon, unboxedUnitDataCon, unboxedUnitTy, unitTy)
import GHC.Core qualified as Core
import GHC.Core.DataCon (DataCon, EqSpec, dataConExTyCoVars, dataConFullSig, dataConGadtProof_maybe, dataConOrigArgTys, dataConRepArgBinders, dataConRepArgTys, dataConRepArity, dataConRepFieldCounts, dataConRepStrictness, dataConTag, dataConTeleBndrs, dataConTyCon, dataConUnivTyVars, dataConWorkId, eqSpecTyVar, eqSpecType, isMarkedStrict, isVanillaDataCon)
import GHC.Core.FVs (exprFreeVars, exprsFreeVars)
import GHC.Core.Make (pAT_ERROR_ID)
import GHC.Core.Predicate (getEqPredTys_maybe)
import GHC.Core.Subst qualified as CoreSubst
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.FVs (tyCoVarsOfCo, tyCoVarsOfType)
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.TyCo.Subst qualified as TySubst
import GHC.Core.TyCon (TyCon, isAlgTyCon, isClassTyCon, isCoinductiveTyCon, isEnumerationTyCon, isNewTyCon, isPromotedDataCon_maybe, isTypeDataTyCon, tyConArity, tyConDataCons, tyConTyVars)
import GHC.Core.Type (isLiftedTypeKind, isManyTy, splitTyConApp_maybe, typeKind)
import GHC.Core.Utils (exprType)
import GHC.Types.Id (Id, idJoinArity, idType, isDataConWorkId_maybe, isJoinId, isPrimOpId_maybe, setIdType, zapJoinId)
import GHC.Types.Literal (LitNumType (..), Literal (..))
import GHC.Types.Unique.Set (nonDetEltsUniqSet)
import GHC.Types.Var (Var, isCoVar, isLocalId, isTyVar, tyVarKind, varType)
import GHC.Types.Var qualified as Var
import GHC.Types.Var.Env (mkInScopeSet)
import GHC.Types.Var.Set (elemVarSet)

-- | The sides of a primitive nominal equality predicate ('getEqPredTys_maybe').
eqSides :: R.Type -> Maybe (R.Type, R.Type)
eqSides t = case getEqPredTys_maybe t of
    Just (R.Nominal, l, r) -> Just (l, r)
    _ -> Nothing

-- | Whether a constructor has retained fields or telescope binders.
retainedTele :: DataCon -> Bool
retainedTele dc = not (null (dataConTeleBndrs dc)) || any (/= Nothing) (dataConRepArgBinders dc)

-- | Recognize the exact simplified Core for the Bool comparison of two tags.
closedEnumTagComparison :: Core.CoreExpr -> Maybe (TyCon, Id, Bool, Core.CoreExpr, Core.CoreExpr)
closedEnumTagComparison expr = do
    (leftCase, leftTag, inner) <- nativeTagCase boolTy expr
    (rightCase, rightTag, result) <- nativeTagCase boolTy inner
    guard (leftTag /= rightTag)
    (tag, tc, _, left) <- nativeTagOperand closed leftCase
    (tag', tc', _, right) <- nativeTagOperand closed rightCase
    guard (tag == tag' && idType tag `eqType` idType tag')
    guard (wiredTagOp DataToTagSmallOp tag || wiredTagOp DataToTagLargeOp tag)
    guard (isEnumerationTyCon tc && not (isTypeDataTyCon tc))
    guard (tc == tc')
    same <- comparison leftTag rightTag result
    guard (not (leftTag `elemVarSet` exprFreeVars right))
    pure (tc, tag, same, left, right)
  where
    closed args _ = null args

    comparison leftTag rightTag result =
        case result of
            Core.Case
                scrut
                binder
                ty
                [ Core.Alt (Core.DataAlt no) [] (Core.Var yesId)
                    , Core.Alt (Core.DataAlt yes) [] (Core.Var noId)
                    ]
                    | ty `eqType` boolTy
                    , tagCaseBinder boolTy binder
                    , no == falseDataCon && yes == trueDataCon
                    , invertedArms yesId noId -> do
                        cmp <- fromTagToEnum scrut
                        False <$ equalsOp leftTag rightTag cmp
            Core.Case
                cmp
                binder
                ty
                [ Core.Alt Core.DEFAULT [] (Core.Var yesId)
                    , Core.Alt (Core.LitAlt (LitNumber LitNumInt 1)) [] (Core.Var noId)
                    ]
                    | ty `eqType` boolTy
                    , tagCaseBinder intPrimTy binder
                    , invertedArms yesId noId ->
                        False <$ equalsOp leftTag rightTag cmp
            _ -> do
                cmp <- fromTagToEnum result
                op <- nativeTagComparisonOp leftTag rightTag cmp
                let equal = wiredTagOp IntEqOp op
                guard (equal || wiredTagOp IntNeOp op)
                pure equal

    invertedArms yes no =
        yes == dataConWorkId trueDataCon
            && no == dataConWorkId falseDataCon
            && idType yes `eqType` boolTy
            && idType no `eqType` boolTy

    equalsOp leftTag rightTag cmp = do
        op <- nativeTagComparisonOp leftTag rightTag cmp
        guard (wiredTagOp IntEqOp op)

    fromTagToEnum e = do
        (Core.Var toEnum, [Core.Type ty, cmp]) <- pure (Core.collectArgs e)
        guard (wiredTagOp TagToEnumOp toEnum && ty `eqType` boolTy)
        pure cmp

-- | Read a strict observation with one alternative and no alternative binders.
nativeTagCase :: R.Type -> Core.CoreExpr -> Maybe (Core.CoreExpr, Id, Core.CoreExpr)
nativeTagCase result (Core.Case scrut binder ty [Core.Alt Core.DEFAULT [] rhs])
    | ty `eqType` result && tagCaseBinder intPrimTy binder = Just (scrut, binder, rhs)
nativeTagCase _ _ = Nothing

-- | Require a non-join term binder with the expected type.
tagCaseBinder :: R.Type -> Id -> Bool
tagCaseBinder ty v = Var.isNonCoVarId v && not (isJoinId v) && idType v `eqType` ty

-- | Read an application to the exact observed Int# binders, in order.
nativeTagComparisonOp :: Id -> Id -> Core.CoreExpr -> Maybe Id
nativeTagComparisonOp leftTag rightTag e = do
    (Core.Var op, [Core.Var lhs, Core.Var rhs]) <- pure (Core.collectArgs e)
    guard (lhs == leftTag && rhs == rightTag && all (tagCaseBinder intPrimTy) [lhs, rhs])
    pure op

-- | Read a lifted tag operand and retain the arguments of its type constructor.
nativeTagOperand :: ([R.Type] -> Core.CoreExpr -> Bool) -> Core.CoreExpr -> Maybe (Id, TyCon, [R.Type], Core.CoreExpr)
nativeTagOperand allowed e = do
    (Core.Var tag, [Core.Type levity, Core.Type t, value]) <- pure (Core.collectArgs e)
    guard (levity `eqType` liftedDataConTy)
    (tc, args) <- splitTyConApp_maybe t
    guard (isLiftedTypeKind (typeKind t) && not (Core.isTyCoArg value) && allowed args value && exprType value `eqType` t)
    pure (tag, tc, args, value)

-- | Match both the wired-in primitive identity and its type.
wiredTagOp :: PrimOp -> Id -> Bool
wiredTagOp op v =
    v == primOpId op && isPrimOpId_maybe v == Just op && idType v `eqType` idType (primOpId op)

{- Note [Repeated constructor scrutiny under defaults]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A case can repeat scrutiny of an already matched variable. Inside a
default branch, GHC omits constructors that the enclosing case selected.
For the exact two-variable Bool shape below, replace the defaults with
explicit constructor arms. Confirm the repeated variables and the full
complement in each table before reusing its field binders.

Keep the left case outermost. Preserve its nullary constructor arm. In
each other left arm, keep the right case and add its original nullary
arm. Only the literal False result is duplicated. The transformation
keeps all field binders on their respective constructor arms and does
not move a join or use a case binder in a new scope.
-}

-- | Complete an exact repeated pair of cases using their enclosing arms.
completeRepeatedCases :: Core.CoreExpr -> Maybe Core.CoreExpr
completeRepeatedCases expr = do
    (left, leftBinder, [Core.Alt Core.DEFAULT [] nonzeroLeft, zeroLeft@(Core.Alt (Core.DataAlt zero) [] leftZeroResult)]) <- boolCase expr
    (right, rightBinder, [Core.Alt Core.DEFAULT [] nonzeroRight, zeroRight@(Core.Alt (Core.DataAlt zero') [] (Core.Var no))]) <- boolCase nonzeroLeft
    let ty = idType left
    guard (left /= right && idType right `eqType` ty && all ordinaryId [left, right])
    (tc, []) <- splitTyConApp_maybe ty
    guard (isAlgTyCon tc && not (isClassTyCon tc || isNewTyCon tc || isCoinductiveTyCon tc || isTypeDataTyCon tc))
    guard (null (tyConTyVars tc) && isLiftedTypeKind (typeKind ty))
    [first, one, two] <- pure (tyConDataCons tc)
    guard (first == zero && first == zero' && map dataConTag [first, one, two] == [1, 2, 3])
    guard (all (\dc -> dataConTyCon dc == tc && isVanillaDataCon dc && not (retainedTele dc)) [first, one, two])
    guard (null (dataConOrigArgTys zero) && dataConRepArity zero == 0)
    guard (all (unaryField ty) [one, two])
    guard (isBoolWorker falseDataCon no)
    (rightInZero, leftZeroBinder, [Core.Alt Core.DEFAULT [] (Core.Var yes), Core.Alt (Core.DataAlt zero'') [] (Core.Var no')]) <- boolCase leftZeroResult
    guard (sameVar right rightInZero && zero'' == zero && isBoolWorker trueDataCon yes && isBoolWorker falseDataCon no')
    (leftAgain, leftInner, leftAlts) <- boolCase nonzeroRight
    guard (sameVar left leftAgain || sameVar leftBinder leftAgain)
    leftRows <- complement ty [one, two] leftAlts
    rows <- forM leftRows $ \(con, field, rhs) -> do
        (rightAgain, rightInner, rightAlts) <- boolCase rhs
        guard (sameVar right rightAgain || sameVar rightBinder rightAgain)
        rightRows <- complement ty [one, two] rightAlts
        let alt = Core.Alt (Core.DataAlt con) [field] (Core.Case (Core.Var right) rightInner boolTy (zeroRight : rightAlts))
        pure (rightInner, map (\(_, v, _) -> v) rightRows, map (\(_, _, row) -> row) rightRows, alt)
    let surrounding = [leftBinder, rightBinder, leftZeroBinder, leftInner]
        siblings = [v | (v, _, _, _) <- rows]
        fieldBinders = [v | (_, v, _) <- leftRows] ++ concat [vs | (_, vs, _, _) <- rows]
        shared = left : right : surrounding ++ fieldBinders
        leaves = concat [rhss | (_, _, rhss, _) <- rows]
    guard (length shared == length (nub shared))
    -- GHC may reuse a dead binder in two sibling alternatives.
    guard (all (`notElem` shared) siblings)
    guard (all (\rhs -> all (\v -> not (v `elemVarSet` exprFreeVars rhs)) (surrounding ++ siblings)) leaves)
    guard (all (not . any isJoinId . nonDetEltsUniqSet . exprFreeVars) leaves)
    pure (Core.Case (Core.Var left) leftBinder boolTy (zeroLeft : [alt | (_, _, _, alt) <- rows]))
  where
    ordinaryId v = Var.isNonCoVarId v && not (isJoinId v) && isManyTy (Var.idMult v)

    boolCase (Core.Case (Core.Var v) binder result alts)
        | ordinaryId binder
        , idType binder `eqType` idType v
        , result `eqType` boolTy =
            Just (v, binder, alts)
    boolCase _ = Nothing

    sameVar expected actual = expected == actual && idType expected `eqType` idType actual && ordinaryId actual

    isBoolWorker dc v = v == dataConWorkId dc && idType v `eqType` boolTy

    unaryField ty dc
        | [source] <- dataConOrigArgTys dc
        , [worker] <- dataConRepArgTys dc
        , [mark] <- dataConRepStrictness dc =
            dataConRepArity dc == 1
                && R.scaledThing source `eqType` ty
                && R.scaledThing worker `eqType` ty
                && R.scaledMult source `eqType` R.scaledMult worker
                && not (isMarkedStrict mark)
        | otherwise = False

    complement ty expected rows = do
        decoded <- forM rows $ \case
            Core.Alt (Core.DataAlt dc) [field] rhs
                | ordinaryId field
                , idType field `eqType` ty
                , exprType rhs `eqType` boolTy ->
                    pure (dc, field, rhs)
            _ -> Nothing
        guard ([dc | (dc, _, _) <- decoded] == expected)
        pure decoded

-- | Recognize the strict tag mismatch guard around a Bool result.
payloadTagGuard :: Core.CoreExpr -> Maybe (TyCon, [R.Type], Id, Core.CoreExpr, Core.CoreExpr, Core.CoreExpr, Core.CoreExpr)
payloadTagGuard expr = do
    ((leftCase, leftTag), (rightCase, rightTag), cmp, resultBinders, matched, different) <- enclosing <|> nested
    (tag, tc, args, left) <- nativeTagOperand unrestrictedOperand leftCase
    (tag', tc', args', right) <- nativeTagOperand unrestrictedOperand rightCase
    guard (length args == tyConArity tc && length args' == tyConArity tc' && exprType left `eqType` exprType right)
    guard (tc == tc' && not (isEnumerationTyCon tc) && tag == tag' && idType tag `eqType` idType tag')
    guard (any (\op -> wiredTagOp op tag && wiredTagOp op tag') [DataToTagSmallOp, DataToTagLargeOp])
    op <- nativeTagComparisonOp leftTag rightTag cmp
    guard (wiredTagOp IntNeOp op)
    let binders = leftTag : rightTag : resultBinders
        arms = exprsFreeVars [matched, different]
    guard (all isLocalId binders && length (nub binders) == length binders)
    guard (all (not . (`elemVarSet` arms)) binders)
    guard (not (leftTag `elemVarSet` exprFreeVars right))
    pure (tc, args, tag, left, right, matched, different)
  where
    enclosing = do
        (scrut, binders, matched, different) <- forwarded <|> direct
        (left, right, cmp) <- tagSpine intPrimTy scrut
        pure (left, right, cmp, binders, matched, different)

    nested = do
        (left, right, selected) <- tagSpine boolTy expr
        (cmp, binder, matched, different) <- resultCase selected
        pure (left, right, cmp, [binder], matched, different)

    tagSpine result e = do
        (leftCase, leftTag, inner) <- nativeTagCase result e
        (rightCase, rightTag, rest) <- nativeTagCase result inner
        pure ((leftCase, leftTag), (rightCase, rightTag), rest)

    direct = do
        (scrut, binder, matched, different) <- resultCase expr
        pure (scrut, [binder], matched, different)

    forwarded = do
        (scrut, outer, inner) <- nativeTagCase boolTy expr
        (Core.Var observed, binder, matched, different) <- resultCase inner
        guard (outer == observed && tagCaseBinder intPrimTy observed)
        pure (scrut, [outer, binder], matched, different)

    resultCase
        ( Core.Case
                scrut
                binder
                ty
                [ Core.Alt Core.DEFAULT [] matched
                    , Core.Alt (Core.LitAlt (LitNumber LitNumInt 1)) [] different@(Core.Var con)
                    ]
            )
            | ty `eqType` boolTy
            , tagCaseBinder intPrimTy binder
            , Just dc <- isDataConWorkId_maybe con
            , dc == falseDataCon || dc == trueDataCon
            , con == dataConWorkId dc
            , idType con `eqType` boolTy
            , exprType matched `eqType` boolTy =
                Just (scrut, binder, matched, different)
    resultCase _ = Nothing

    unrestrictedOperand _ (Core.Var v) = Var.isNonCoVarId v && not (isJoinId v) && isManyTy (Var.idMult v)
    unrestrictedOperand _ _ = False

{- Note [Unboxed unit join arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can give a local join one unused argument of type (# #). A jump with
the wired unboxed unit already supplies a value. Bind the lifted result
lazily and use that binder at the jump. This preserves demand on the join
body and the scope of its free variables. A general unboxed expression at
the call site can diverge, so require the actual unit worker at each use.
A dominating case identifies its scrutinee and case binder with the
selected constructor. A repeated case can select that arm using the
original field binders. The dominating case still evaluates the scrutinee.

A jump in the body of a nested join remains in tail position when every
use of that join is also a saturated tail jump. If the shared result
cannot be checked before its caller supplies a refinement, replace these
jumps with the original right-hand side by capture-avoiding substitution.
An empty case can then use the nominal equalities in its own branch.
-}

-- | Check the join signature and the absence of the token in terms and types.
unitJoin :: Id -> Core.CoreExpr -> Id -> Core.CoreExpr -> Bool
unitJoin join fun token rhs =
    isJoinId join
        && idJoinArity join == 1
        && Var.isNonCoVarId token
        && idType token `eqType` unboxedUnitTy
        && idType join `eqType` exprType fun
        && isLiftedTypeKind (typeKind (exprType rhs))
        && not (token `elemVarSet` exprFreeVars rhs || join `elemVarSet` exprFreeVars rhs)

-- | Recognize the wired value, including its type on a raw Core input.
isUnitToken :: Core.CoreExpr -> Bool
isUnitToken (Core.Var v) = v == dataConWorkId unboxedUnitDataCon && idType v `eqType` unboxedUnitTy
isUnitToken _ = False

{- | Replace validated jumps with a variable of the result type. A jump can
occur in the tail of a case, let, or nested join. Check all occurrences
before selecting an arm. See Note [Unboxed unit join arguments].
-}
stripUnitJumps :: Id -> R.Type -> Core.CoreExpr -> Maybe Core.CoreExpr
stripUnitJumps join result = go
  where
    mentions e = join `elemVarSet` exprFreeVars e
    go e | not (mentions e) = Just e
    go (Core.App (Core.Var f) arg) | f == join, idType f `eqType` idType join, isUnitToken arg = Just (Core.Var (setIdType (zapJoinId join) result))
    go (Core.Case scrut binder ty alts)
        | not (mentions scrut || mentions (Core.Type ty) || annotation binder) =
            Core.Case scrut binder ty <$> mapM arm alts
    go (Core.Let (Core.NonRec inner fun@(Core.Lam token rhs)) body)
        | unitJoin inner fun token rhs
        , not (annotation inner || annotation token)
        , isJust (stripUnitJumps inner (exprType rhs) body) =
            Core.Let <$> (Core.NonRec inner . Core.Lam token <$> go rhs) <*> go body
    go (Core.Let bind e)
        | not (any mentions (Core.rhssOfBind bind)) && not (any annotation (Core.bindersOf bind)) = Core.Let bind <$> go e
    go _ = Nothing
    arm (Core.Alt tag bs rhs) | not (any annotation bs) = Core.Alt tag bs <$> go rhs
    arm _ = Nothing
    annotation v = mentions (Core.Type (varType v)) || Var.isNonCoVarId v && mentions (Core.Type (Var.idMult v))

-- | Specialize repeated cases on the paths to a one-token join.
specialiseUnitJoin :: Id -> Core.CoreExpr -> Core.CoreExpr -> Maybe Core.CoreExpr
specialiseUnitJoin join rhs body
    | not (mentions body) = Nothing
    | otherwise = do
        result <- visit [] body
        if mentions result then Nothing else Just result
  where
    free = exprFreeVars rhs
    mentions e = join `elemVarSet` exprFreeVars e
    visit _ e | not (mentions e) = Just e
    visit facts (Core.Case (Core.Var tested) old _ arms)
        | Just known <- lookup tested facts = select old arms known >>= visit facts
    visit facts (Core.Case scrut binder ty alts)
        | safeBinder facts binder = Core.Case scrut binder ty <$> mapM (arm facts scrut binder) alts
    visit facts (Core.App (Core.Var f) arg)
        | f == join && isUnitToken arg
        , Core.Case (Core.Var tested) old _ arms <- rhs =
            lookup tested facts >>= select old arms
    visit _ _ = Nothing

    arm facts scrut binder (Core.Alt tag bs e)
        | all (safeBinder facts) bs =
            let next = case (scrut, tag) of
                    (Core.Var v, Core.DataAlt dc)
                        | isVanillaDataCon dc
                        , Just (tc, _) <- splitTyConApp_maybe (idType v)
                        , tc == dataConTyCon dc ->
                            let known = (dc, binder, bs)
                             in (v, known) : (binder, known) : facts
                    _ -> facts
             in Core.Alt tag bs <$> visit next e
        | otherwise = Nothing
    safeBinder facts v =
        v /= join && not (v `elemVarSet` free) && all (\(key, (_, binder, fields)) -> v /= key && v /= binder && v `notElem` fields) facts

    select old arms (dc, binder, fields) = do
        Core.Alt tag bs e <- find (matches (Core.DataAlt dc)) arms <|> find (matches Core.DEFAULT) arms
        let actual = if tag == Core.DEFAULT then [] else fields
            pairs = zip (old : bs) (binder : actual)
        if length bs /= length actual || not (all compatible pairs)
            then Nothing
            else
                let env = [(from, Core.Var to) | (from, to) <- pairs]
                    scope = mkInScopeSet (exprsFreeVars (e : map snd env))
                 in Just (CoreSubst.substExpr (CoreSubst.mkOpenSubst scope env) e)
    matches tag (Core.Alt other _ _) = tag == other
    compatible (a, b) = Var.isNonCoVarId a && Var.isNonCoVarId b && idType a `eqType` idType b && isLiftedTypeKind (typeKind (idType a))

{- Note [Repeated scrutiny in an ordinary default alternative]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An outer constructor case already evaluates its scrutinee. In its
DEFAULT arm, only constructors absent from the explicit outer arms can
occur. If a case in each dispatch arm tests the exact outer case binder
and lists that complement, specialize the dispatch separately for each
remaining constructor. Keep the outer case and the dispatch in their
original order. Bind the original lazy field values in the outer arm
and substitute them into the selected inner arm.
-}

-- | Specialize an ordinary default with an exact repeated constructor dispatch.
specialiseCaseDefault :: Id -> TyCon -> [R.Type] -> [Core.CoreAlt] -> Maybe [Core.CoreAlt]
specialiseCaseDefault outer tc params (Core.Alt Core.DEFAULT [] original@(Core.Case disc@(Core.Var discriminant) middle result alternatives) : explicit@(_ : _))
    | isManyTy (Var.idMult outer)
    , isAlgTyCon tc && not (isNewTyCon tc || isClassTyCon tc || isCoinductiveTyCon tc || isTypeDataTyCon tc)
    , Var.isNonCoVarId middle && middle /= outer && discriminant /= outer
    , not (null alternatives) = do
        given <- traverse ctor explicit
        let live = tyConDataCons tc
            remaining = filter (`notElem` given) live
        guard (length given == length (nub given) && all (`elem` live) given && not (null remaining))
        repeated <- traverse (recheck remaining) alternatives
        expanded <- traverse (expand repeated) remaining
        pure (explicit ++ expanded)
  where
    ctor (Core.Alt (Core.DataAlt dc) _ _) = Just dc
    ctor _ = Nothing
    recheck remaining (Core.Alt tag scope (Core.Case (Core.Var observed) inner ty arms)) = do
        guard (outer == observed && idType outer `eqType` idType observed)
        guard (Var.isNonCoVarId inner && inner /= outer && idType inner `eqType` idType outer && isManyTy (Var.idMult inner))
        guard (outer `notElem` scope && ty `eqType` result && map ctor arms == map Just remaining)
        pure (tag, scope, inner, arms)
    recheck _ _ = Nothing
    expand repeated dc = do
        let source = dataConOrigArgTys dc
            worker = dataConRepArgTys dc
            univ = dataConUnivTyVars dc
            fieldTypes = map (TySubst.substTy (TySubst.zipTvSubst univ params) . R.scaledThing) worker
        guard (isVanillaDataCon dc && not (retainedTele dc) && length univ == length params)
        guard (length source == length worker && dataConRepFieldCounts dc == replicate (length source) 1)
        guard (and (zipWith (\a b -> R.scaledThing a `eqType` R.scaledThing b) source worker))
        selected <- forM repeated $ \(tag, scope, inner, arms) -> do
            Core.Alt _ bs rhs <- findAlt dc arms
            guard (inner `notElem` bs && not (inner `elemVarSet` exprFreeVars (Core.mkLams bs rhs)))
            guard (length bs == length fieldTypes && and (zipWith validField bs fieldTypes))
            guard (length bs == length (nub bs) && all (\v -> not (varUsedInTypes v bs rhs)) bs)
            pure (tag, scope, bs, rhs)
        (_, _, fields, _) : _ <- pure selected
        let enclosing = outer : middle : concat [scope | (_, scope, _, _) <- selected]
        guard (all (\v -> v `notElem` enclosing && not (v `elemVarSet` exprFreeVars original)) fields)
        let rebuild (tag, scope, bs, rhs) =
                let replacements = zip bs (map Core.Var fields)
                    liveScope = mkInScopeSet (exprsFreeVars (rhs : map snd replacements))
                 in Core.Alt tag scope (CoreSubst.substExpr (CoreSubst.mkOpenSubst liveScope replacements) rhs)
        pure (Core.Alt (Core.DataAlt dc) fields (Core.Case disc middle result (map rebuild selected)))
    validField v t =
        Var.isNonCoVarId v && isManyTy (Var.idMult v) && isLiftedTypeKind (typeKind t) && idType v `eqType` t
specialiseCaseDefault _ _ _ _ = Nothing

-- | Separate the exact wired failure from the explicit constructor arms.
ordinaryFailureCase :: Core.CoreExpr -> Maybe (Id, Id, R.Type, [Core.CoreAlt])
ordinaryFailureCase (Core.Case (Core.Var v) b result (Core.Alt Core.DEFAULT [] rhs : kept))
    | all ordinaryCaseValue [v, b]
    , idType v `eqType` idType b
    , isLiftedTypeKind (typeKind (idType v))
    , isWiredCaseFailure result rhs =
        Just (v, b, result, kept)
ordinaryFailureCase _ = Nothing

-- | An ordinary value binder or occurrence in a case.
ordinaryCaseValue :: Id -> Bool
ordinaryCaseValue v = Var.isNonCoVarId v && not (isJoinId v)

-- | A wired match failure with the native unit argument and result kind.
isWiredCaseFailure :: R.Type -> Core.CoreExpr -> Bool
isWiredCaseFailure result (Core.Case failure marker result' [])
    | ordinaryCaseValue marker
    , result `eqType` result'
    , idType marker `eqType` unitTy
    , (Core.Var err, [Core.Type rep, Core.Type ty, Core.Lit (LitString _)]) <- Core.collectArgs failure =
        err == pAT_ERROR_ID
            && idType err `eqType` idType pAT_ERROR_ID
            && rep `eqType` liftedRepTy
            && ty `eqType` unitTy
            && exprType failure `eqType` unitTy
isWiredCaseFailure _ _ = False

{- Note [Failure joins over a shared index]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A one-shot unit join can share the pattern failure for two strict
constructor cases. Require a complete outer case and the same second
scrutinee in every arm. Its explicit constructor must match the outer
constructor. Only its default can jump to the exact failure join.

Require one shared nominal index column. The live EqSpec at that
column must name a different promoted constructor for every arm.
Verify the actual coercion binders of both selected arms against
their instantiated EqSpecs. The importer keeps both cases and uses
the selected outer coercion with the slot of each omitted inner arm.
Both constructor tables must be live. This rule does not translate
the failure as a value or relax the demand on either scrutinee.
-}

-- | The evidence permitted for omitted ordinary constructor alternatives.
data CaseApartness
    = InferApartness
    | FailureDefault [Var]
    | AppliedFailureDefault [Var]
    | RetainedFailureDefault
    | FailureJoin [(DataCon, Int)] [(DataCon, (Var, Core.CoreExpr, Id, Core.CoreAlt))]
    | FailureJoinInner Var [(DataCon, Int)]
    | NominalFailurePath Id [(Ty, Ty, Co)]

-- | Recognize the exact two-case matrix and its shared nominal index.
indexedFailureJoin :: Id -> Core.CoreExpr -> Id -> R.Type -> [Core.CoreAlt] -> Maybe CaseApartness
indexedFailureJoin join (Core.Var x) binder result alts = do
    (tc, args) <- splitTyConApp_maybe (idType x)
    guard (all ordinaryCaseValue [x, binder] && idType x `eqType` idType binder)
    guard (isLiftedTypeKind (typeKind result))
    let native = tyConDataCons tc
    guard ([dc | Core.Alt (Core.DataAlt dc) _ _ <- alts] == native && length alts == length native)
    case catMaybes [atColumn native col v | (col, R.TyVarTy v) <- zip [0 ..] args] of
        [plan] -> pure plan
        _ -> Nothing
  where
    atColumn native col v = do
        specs <- mapM (nominalSlot col v) native
        let heads = [headCon | (_, _, headCon) <- specs]
        guard (length heads > 1 && length (nub heads) == length heads)
        verified@((y, _) : _) <- zipWithM (armEvidence v) alts specs
        guard (all (\(y', _) -> y == y' && idType y `eqType` idType y') verified)
        pure (FailureJoin (zip native [pos | (pos, _, _) <- specs]) (map snd verified))

    armEvidence
        v
        ( Core.Alt
                (Core.DataAlt dc)
                bs
                rhs@( Core.Case
                            scrut@(Core.Var y)
                            inner
                            innerResult
                            [ Core.Alt Core.DEFAULT [] jump@(Core.App (Core.Var f) arg)
                                , selected@(Core.Alt (Core.DataAlt dc') bs' success)
                                ]
                        )
            )
        (pos, eq, _) = do
            let bound = binder : inner : bs ++ bs'
            guard (length bound == length (nub bound) && all (`notElem` bound) [join, x, y, v])
            guard (all ordinaryCaseValue [y, inner] && x /= y && idType y `eqType` idType inner)
            guard (innerResult `eqType` result && exprType jump `eqType` result && exprType success `eqType` result)
            guard (f == join && idType f `eqType` idType join && isUnitToken arg && dc == dc')
            guard (not (join `elemVarSet` exprFreeVars (Core.mkLams bs' success)))
            guard (not (binder `elemVarSet` exprFreeVars (Core.mkLams bs rhs)))
            co <- exactCaseCo x v dc pos eq bs
            _ <- exactCaseCo y v dc pos eq bs'
            pure (y, (dc, (co, scrut, inner, selected)))
    armEvidence _ _ _ = Nothing
indexedFailureJoin _ _ _ _ _ = Nothing

-- | Locate a native EqSpec slot at the given universal index column.
nominalSlot :: Int -> Var -> DataCon -> Maybe (Int, EqSpec, DataCon)
nominalSlot col idx dc = do
    let (univ, _, specs, _, _, _) = dataConFullSig dc
        exs = dataConExTyCoVars dc
    Nothing <- pure (dataConGadtProof_maybe dc)
    guard (not (retainedTele dc) && all isTyVar exs)
    u <- listToMaybe (drop col univ)
    [(slot, eq)] <- pure [(i, s) | (i, s) <- zip [0 ..] specs, eqSpecTyVar s == u]
    (tc, args) <- splitTyConApp_maybe (eqSpecType eq)
    headCon <- isPromotedDataCon_maybe tc
    (carrier, []) <- splitTyConApp_maybe (tyVarKind idx)
    guard (dataConTyCon headCon == carrier && length args == tyConArity tc)
    guard (isAlgTyCon carrier && not (isNewTyCon carrier || isClassTyCon carrier || isCoinductiveTyCon carrier))
    pure (length exs + slot, eq, headCon)

-- | Check the actual lexical coercion against its instantiated live EqSpec.
exactCaseCo :: Id -> Var -> DataCon -> Int -> EqSpec -> [Var] -> Maybe Var
exactCaseCo scrut idx dc pos spec bs = do
    v <- exactNominalCaseCo scrut dc pos spec bs
    (lhs, _) <- eqSides (varType v)
    guard (lhs `eqType` R.TyVarTy idx)
    pure v

-- | Check one named nominal slot against the instantiated native telescope.
exactNominalCaseCo :: Id -> DataCon -> Int -> EqSpec -> [Var] -> Maybe Var
exactNominalCaseCo scrut dc pos spec bs = do
    (tc, params) <- splitTyConApp_maybe (idType scrut)
    let univ = dataConUnivTyVars dc
        exs = dataConExTyCoVars dc
        actualExs = take (length exs) bs
    guard (tc == dataConTyCon dc && length univ == length params && length actualExs == length exs && all isTyVar actualExs)
    v <- listToMaybe (drop pos bs)
    guard (isCoVar v)
    (lhs, rhs) <- eqSides (varType v)
    let inst = TySubst.substTyWith (univ ++ exs) (params ++ map R.TyVarTy actualExs)
    guard (lhs `eqType` inst (R.TyVarTy (eqSpecTyVar spec)) && rhs `eqType` inst (eqSpecType spec))
    pure v

-- | Whether a field binder occurs in any later binder's type or in a type or coercion inside @rhs@.
varUsedInTypes :: Var -> [Var] -> Core.CoreExpr -> Bool
varUsedInTypes x xs rhs = any ((x `elemVarSet`) . tyCoVarsOfType . varType) xs || go rhs
  where
    go (Core.Type t) = x `elemVarSet` tyCoVarsOfType t
    go (Core.Coercion co) = x `elemVarSet` tyCoVarsOfCo co
    go (Core.Lam v e) = x `elemVarSet` tyCoVarsOfType (varType v) || (v /= x && go e)
    go (Core.App f a) = go f || go a
    go (Core.Let (Core.NonRec b r) e) = x `elemVarSet` tyCoVarsOfType (varType b) || go r || (b /= x && go e)
    go (Core.Let (Core.Rec ps) e) =
        any (\(b, _) -> x `elemVarSet` tyCoVarsOfType (varType b)) ps
            || (all ((/= x) . fst) ps && (any (go . snd) ps || go e))
    go (Core.Case sc cb r alts) =
        go sc
            || x `elemVarSet` tyCoVarsOfType (varType cb)
            || x `elemVarSet` tyCoVarsOfType r
            || (cb /= x && any altHas alts)
    go (Core.Cast e co) = go e || x `elemVarSet` tyCoVarsOfCo co
    go (Core.Tick _ e) = go e
    go (Core.Pack schema w e) = x `elemVarSet` tyCoVarsOfType schema || x `elemVarSet` tyCoVarsOfType w || go e
    go (Core.Unpack w p pkg body) =
        x `elemVarSet` tyCoVarsOfType (varType w)
            || x `elemVarSet` tyCoVarsOfType (varType p)
            || go pkg
            || (w /= x && p /= x && go body)
    go Core.Var{} = False
    go Core.Lit{} = False
    altHas (Core.Alt _ bs e) = any ((x `elemVarSet`) . tyCoVarsOfType . varType) bs || (x `notElem` bs && go e)

-- | The alternative of a constructor.
findAlt :: DataCon -> [Core.CoreAlt] -> Maybe Core.CoreAlt
findAlt dc = find is
  where
    is (Core.Alt (Core.DataAlt dc') _ _) = dc == dc'
    is _ = False

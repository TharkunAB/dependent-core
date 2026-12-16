{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Discover Core references and order declaration dependencies before translation.
module DHCore.DepImport.CoreDependencies (
    declTypesFor,
    exprAllVarNames,
    exprCoAxiomRules,
    exprCoRuleTyCons,
    exprCoTyCons,
    exprGlobalIds,
    exprTyCons,
    maskSubst,
    orderBindsForSlots,
    pinnedSourceDefs,
    splitRecBinds,
    splitRecBindsExact,
    typeSlotRefs,
    unmasked,
) where

import DHCore.DepImport.Family qualified as Fam
import Data.Graph (SCC (..), stronglyConnComp)
import Data.IntMap.Strict qualified as IntMap
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Set qualified as Set
import GHC.Core qualified as Core
import GHC.Core.Coercion (coercionKind)
import GHC.Core.Coercion.Axiom (CoAxiomRule, coAxBranchLHS, coAxBranchRHS, coAxBranchTyVars)
import GHC.Core.DataCon (ConTeleBndr (..), dataConExTyCoVars, dataConFullSig, dataConGadtProof_maybe, dataConRetainedResultProofs, dataConTeleBndrs, dataConWorkId, eqSpecType)
import GHC.Core.TyCo.FVs (tyCoVarsOfType, tyConsOfType)
import GHC.Core.TyCo.Rep qualified as R
import GHC.Core.TyCo.Subst qualified as TySubst
import GHC.Core.TyCon (TyCon, isAlgTyCon, isNewTyCon, isTypeFamilyTyCon, tyConDataCons, tyConName, tyConResKind, tyConTyVars)
import GHC.Core.Type (coreFullView, coreView, isTYPEorCONSTRAINT, newTyConInstRhs)
import GHC.Data.Pair (Pair (..))
import GHC.Types.Id (Id, idName, idType, sourceTableId_maybe)
import GHC.Types.Name (Name, getOccString, nameModule_maybe)
import GHC.Types.Unique.Set (nonDetEltsUniqSet)
import GHC.Types.Var (Var, VarBndr (..), isId, tyVarKind, varName, varType)
import GHC.Types.Var.Set (elemVarSet)

-- | Collect type constructors inside a coercion. When @includeApp@ is 'True', include 'R.TyConAppCo' heads.
coTyCons :: Bool -> R.Coercion -> [TyCon]
coTyCons includeApp = coRefs (\tc -> [tc | includeApp]) (maybe [] pure . Fam.ordinaryRuleTyCon)

-- | Collect explicit occurrences without traversing types, Ids or metadata.
coRefs :: (TyCon -> [a]) -> (CoAxiomRule -> [a]) -> R.Coercion -> [a]
coRefs appRefs ruleRefs = go
  where
    go co = case co of
        R.Refl _ -> []
        R.GRefl _ _ mco -> mcoTyCons mco
        R.TyConAppCo _ tc cos -> appRefs tc ++ concatMap go cos
        R.AppCo c1 c2 -> go c1 ++ go c2
        R.ForAllCo _ _ _ mco kco bco -> go mco ++ mcoTyCons kco ++ go bco
        R.FunCo _ _ _ ma mult c1 c2 -> go ma ++ go mult ++ go c1 ++ go c2
        R.DepFunCo _ _ _ dco bco -> mcoTyCons dco ++ go bco
        R.CoVarCo _ -> []
        R.AxiomCo rule cos -> ruleRefs rule ++ concatMap go cos
        R.UnivCo _ _ _ _ _ -> []
        R.SymCo c -> go c
        R.TransCo c1 c2 -> go c1 ++ go c2
        R.SelCo _ c -> go c
        R.LRCo _ c -> go c
        R.InstCo c1 c2 -> go c1 ++ go c2
        R.KindCo c -> go c
        R.SubCo c -> go c
        R.TermAppCo _ c -> go c
        R.HoleCo _ -> []
    mcoTyCons R.MRefl = []
    mcoTyCons (R.MCo c) = go c

-- | Collect type constructors appearing inside coercions of a Core expression.
exprCoTyCons :: Bool -> Core.CoreExpr -> [TyCon]
exprCoTyCons includeApp = exprCoRefs (coTyCons includeApp)

-- | Traverse the explicit coercions in a Core RHS.
exprCoRefs :: (R.Coercion -> [a]) -> Core.CoreExpr -> [a]
exprCoRefs refs = go
  where
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ r) b) = go r ++ go b
    go (Core.Let (Core.Rec ps) b) = concatMap (go . snd) ps ++ go b
    go (Core.Case s _ _ alts) = go s ++ concatMap (\(Core.Alt _ _ r) -> go r) alts
    go (Core.Cast e co) = go e ++ refs co
    go (Core.Tick _ e) = go e
    go (Core.Coercion co) = refs co
    go (Core.Pack _ _ e) = go e
    go (Core.Unpack _ _ s b) = go s ++ go b
    go _ = []

-- | Collect 'R.AxiomCo' rule type constructors occurring inside a Core expression.
exprCoRuleTyCons :: Core.CoreExpr -> [TyCon]
exprCoRuleTyCons = exprCoTyCons False

-- | Collect axiom rules used in explicit Core casts and coercions.
exprCoAxiomRules :: Core.CoreExpr -> [CoAxiomRule]
exprCoAxiomRules = exprCoRefs (coRefs (const []) pure)

-- | Keep the elements at positions where the mask is 'Nothing'.
unmasked :: [Maybe R.Type] -> [a] -> [a]
unmasked mask xs = [x | (Nothing, x) <- zip mask xs]

-- | Substitution replacing each masked parameter variable with its specialized kind.
maskSubst :: [Maybe R.Type] -> [Var] -> TySubst.Subst
maskSubst mask tvs =
    TySubst.zipTvSubst [v | (Just _, v) <- zip mask tvs] [k | Just k <- mask]

{- | Collect 'R.AxiomCo' rule type constructors occurring inside 'R.CastTy' or
'R.CoercionTy' nodes of a GHC type. See Note [Form A declarations over slots].
-}
typeCoRuleTyCons :: R.Type -> [TyCon]
typeCoRuleTyCons t
    | Just t' <- coreView t = typeCoRuleTyCons t'
typeCoRuleTyCons t = case t of
    R.CastTy inner co -> typeCoRuleTyCons inner ++ coTyCons False co
    R.CoercionTy co -> coTyCons False co
    R.AppTy f a -> typeCoRuleTyCons f ++ typeCoRuleTyCons a
    R.TyConApp _ ts -> concatMap typeCoRuleTyCons ts
    R.FunTy _ m mult a b -> concatMap typeCoRuleTyCons [m, mult, a, b]
    R.ForAllTy m (Bndr b _) body -> typeCoRuleTyCons m ++ typeCoRuleTyCons (varType b) ++ typeCoRuleTyCons body
    R.DepFunTy _ b body -> typeCoRuleTyCons (idType b) ++ typeCoRuleTyCons body
    R.DepDictTy b body -> typeCoRuleTyCons (idType b) ++ typeCoRuleTyCons body
    R.ExistsTy _ v body -> typeCoRuleTyCons (tyVarKind v) ++ typeCoRuleTyCons body
    R.TermAppTy _ a -> typeCoRuleTyCons a
    R.ClassAppTy _ ts d a k -> concatMap typeCoRuleTyCons (d : a : k : ts)
    R.TyVarTy{} -> []
    R.TermVarTy{} -> []
    R.LitTy{} -> []

-- | Collect the declaration types of @tc@ specialized by kind mask @mask@.
declTypesFor :: Fam.FamilyEnv -> TyCon -> [Maybe R.Type] -> [R.Type]
declTypesFor families tc mask =
    let tvs = tyConTyVars tc
        kSubst = maskSubst mask tvs
        sub = TySubst.substTy kSubst
        paramKds = map (sub . tyVarKind) (unmasked mask tvs) ++ [sub (tyConResKind tc)]
     in paramKds
            ++ if isTypeFamilyTyCon tc
                then case Fam.lookupFamily families tc of
                    Right decl
                        | all isNothing mask
                        , Fam.familyFlavour decl == Fam.OpenFamily
                        , any (any hasTypeOrConstraintPat . coAxBranchLHS . snd) (Fam.familyBranches decl) ->
                            []
                        | otherwise ->
                            concat
                                [ let bsub = branchSub br
                                   in map bsub (coAxBranchRHS br : coAxBranchLHS br ++ map tyVarKind (coAxBranchTyVars br))
                                | (_, (_, br)) <- Fam.specializedBranches mask decl
                                ]
                    Left _ -> map sub (lambdaDeclTypes families tc)
                else
                    if isNewTyCon tc
                        then
                            let allTys = [maybe (R.TyVarTy v) id m | (m, v) <- zip mask tvs]
                             in [newTyConInstRhs tc allTys]
                        else
                            if isAlgTyCon tc
                                then concatMap conDeclTypes (tyConDataCons tc)
                                else []
  where
    branchSub br =
        let btvs = coAxBranchTyVars br
            pairs =
                [ (v, k)
                | (p, Just k) <- zip (coAxBranchLHS br) mask
                , R.TyVarTy v <- [coreFullView p]
                , v `elem` btvs
                ]
         in TySubst.substTy (TySubst.zipTvSubst (map fst pairs) (map snd pairs))
    hasTypeOrConstraintPat t
        | Just t' <- coreView t = hasTypeOrConstraintPat t'
        | isTYPEorCONSTRAINT t = True
        | R.TyConApp _ args <- t = any hasTypeOrConstraintPat args
        | R.AppTy f x <- t = hasTypeOrConstraintPat f || hasTypeOrConstraintPat x
        | otherwise = False
    conDeclTypes dc =
        let (univs, _, eqSpec, theta, args, _) = dataConFullSig dc
            sub = TySubst.substTy (maskSubst mask univs)
            proofTys = maybe (map (sub . eqSpecType) eqSpec) (map sub . snd) (dataConGadtProof_maybe dc)
         in map (sub . varType) (dataConExTyCoVars dc)
                ++ proofTys
                ++ map (sub . varType) (dataConRetainedResultProofs dc)
                ++ map sub theta
                ++ map (sub . R.scaledThing) args
                ++ map (sub . varType . ctb_var) (dataConTeleBndrs dc)

-- | Collect type-constructor applications, free variables, and coercion endpoint types inside a GHC type.
typeSlotRefs :: R.Type -> ([(TyCon, [R.Type])], [Var], [R.Type])
typeSlotRefs = go Set.empty
  where
    go bound t
        | Just t' <- coreView t = go bound t'
    go bound t = case t of
        R.TyConApp tc args ->
            let (tcs, vs, cs) = goMany bound args
             in ((tc, args) : tcs, vs, cs)
        R.AppTy f a -> combine (go bound f) (go bound a)
        R.FunTy _ m mult a b -> goMany bound [m, mult, a, b]
        R.ForAllTy m (Bndr b _) body ->
            combine (goMany bound [m, varType b]) (go (Set.insert (varName b) bound) body)
        R.DepFunTy _ b body ->
            combine (go bound (idType b)) (go (Set.insert (idName b) bound) body)
        R.DepDictTy b body ->
            combine (go bound (idType b)) (go (Set.insert (idName b) bound) body)
        R.ExistsTy _ v body ->
            combine (go bound (tyVarKind v)) (go (Set.insert (varName v) bound) body)
        R.TermAppTy f a ->
            let (tcs, vs, cs) = go bound a
             in (tcs, if idName f `Set.member` bound then vs else f : vs, cs)
        R.TermVarTy v ->
            ([], [v | not (idName v `Set.member` bound)], [])
        R.TyVarTy v ->
            ([], [v | not (varName v `Set.member` bound)], [])
        R.ClassAppTy sel ts d a k ->
            let (tcs, vs, cs) = goMany bound (d : a : k : ts)
             in (tcs, if idName sel `Set.member` bound then vs else sel : vs, cs)
        R.CastTy inner co ->
            let Pair l r = coercionKind co
             in combine (go bound inner) ([], [], [l, r])
        R.CoercionTy co ->
            let Pair l r = coercionKind co
             in ([], [], [l, r])
        R.LitTy{} -> ([], [], [])

    goMany bound = foldr (combine . go bound) ([], [], [])
    combine (t1, v1, c1) (t2, v2, c2) = (t1 ++ t2, v1 ++ v2, c1 ++ c2)

{- | The types in the equations of a type lambda or case: the right sides and
the kinds of the variables. The declaration walkers visit them as they visit
the equations of a family. See Note [Type-level lambdas]
in DHCore.DepImport.Translate.
-}
lambdaDeclTypes :: Fam.FamilyEnv -> TyCon -> [R.Type]
lambdaDeclTypes families tc =
    concat [coAxBranchRHS b : map tyVarKind (coAxBranchTyVars b) | b <- fromMaybe [] (Fam.lambdaBranches families tc)]

-- | Collect all type constructors occurring in a Core expression's types and coercions.
exprTyCons :: Core.CoreExpr -> [TyCon]
exprTyCons = go
  where
    go (Core.Var v) = nonDetEltsUniqSet (tyConsOfType (idType v))
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam b e) = nonDetEltsUniqSet (tyConsOfType (varType b)) ++ go e
    go (Core.Let (Core.NonRec b rhs) body) =
        nonDetEltsUniqSet (tyConsOfType (varType b)) ++ go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) =
        concatMap (\(b, r) -> nonDetEltsUniqSet (tyConsOfType (varType b)) ++ go r) ps ++ go body
    go (Core.Case s b r alts) =
        go s
            ++ nonDetEltsUniqSet (tyConsOfType (varType b))
            ++ nonDetEltsUniqSet (tyConsOfType r)
            ++ concatMap (\(Core.Alt _ bs rhs) -> concatMap (nonDetEltsUniqSet . tyConsOfType . varType) bs ++ go rhs) alts
    go (Core.Cast e co) =
        let Pair l r = coercionKind co
         in go e ++ nonDetEltsUniqSet (tyConsOfType l) ++ nonDetEltsUniqSet (tyConsOfType r)
    go (Core.Tick _ e) = go e
    go (Core.Type t) = nonDetEltsUniqSet (tyConsOfType t)
    go (Core.Coercion co) =
        let Pair l r = coercionKind co
         in nonDetEltsUniqSet (tyConsOfType l) ++ nonDetEltsUniqSet (tyConsOfType r)
    go (Core.Pack exTy witTy e) =
        nonDetEltsUniqSet (tyConsOfType exTy) ++ nonDetEltsUniqSet (tyConsOfType witTy) ++ go e
    go (Core.Unpack tv b scrut body) =
        nonDetEltsUniqSet (tyConsOfType (varType tv))
            ++ nonDetEltsUniqSet (tyConsOfType (varType b))
            ++ go scrut
            ++ go body

-- | Collect all variable names (both local and global top-level 'Id's) occurring in a Core expression.
exprAllVarNames :: Core.CoreExpr -> [Name]
exprAllVarNames = go
  where
    go (Core.Var v) = [idName v]
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ rhs) body) = go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) = concatMap (go . snd) ps ++ go body
    go (Core.Case s _ _ alts) = go s ++ concatMap (\(Core.Alt _ _ rhs) -> go rhs) alts
    go (Core.Cast e _) = go e
    go (Core.Tick _ e) = go e
    go (Core.Type _) = []
    go (Core.Coercion _) = []
    go (Core.Pack _ _ e) = go e
    go (Core.Unpack _ _ scrut body) = go scrut ++ go body

-- | Collect variable names occurring inside 'Core.Type' arguments of a Core expression.
exprTypeVarNames :: Core.CoreExpr -> [Name]
exprTypeVarNames = go
  where
    go (Core.Var _) = []
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ rhs) body) = go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) = concatMap (go . snd) ps ++ go body
    go (Core.Case s _ r alts) =
        go s
            ++ map varName (nonDetEltsUniqSet (tyCoVarsOfType r))
            ++ concatMap (\(Core.Alt _ _ rhs) -> go rhs) alts
    go (Core.Cast e _) = go e
    go (Core.Tick _ e) = go e
    go (Core.Type t) = map varName (nonDetEltsUniqSet (tyCoVarsOfType t))
    go (Core.Coercion _) = []
    go (Core.Pack _ w e) = map varName (nonDetEltsUniqSet (tyCoVarsOfType w)) ++ go e
    go (Core.Unpack _ _ scrut body) = go scrut ++ go body

-- | Split a 'Core.Rec' group into topological strongly connected components, tracking both variable (local and global) and @T:f@ dependencies.
splitRecBinds :: [(Id, Core.CoreExpr)] -> [Core.CoreBind]
splitRecBinds = splitRecBindsWith True

-- | Split an equation group using the actual family and binder Names.
splitRecBindsExact :: [(Id, Core.CoreExpr)] -> [Core.CoreBind]
splitRecBindsExact = splitRecBindsWith False

splitRecBindsWith :: Bool -> [(Id, Core.CoreExpr)] -> [Core.CoreBind]
splitRecBindsWith allowTableOccurrence pairs = map toBind (stronglyConnComp nodes)
  where
    keyOf v = idName v
    groupNames = Map.fromList [(idName v, ()) | (v, _) <- pairs]
    srcTcMap =
        Map.fromList $
            [ (tyConName tc, idName v)
            | (v, _) <- pairs
            , Just tc <- [sourceTableId_maybe v]
            ]
    srcNameMap = Map.fromList [("T:" ++ getOccString v, idName v) | (v, _) <- pairs]
    tcDeps tcs =
        [ nm
        | tc <- tcs
        , let table = tyConName tc
              fallback = if allowTableOccurrence then Map.lookup (getOccString table) srcNameMap else Nothing
        , Just nm <- [Map.lookup table srcTcMap <|> fallback]
        ]
    (<|>) :: Maybe a -> Maybe a -> Maybe a
    Just x <|> _ = Just x
    Nothing <|> y = y
    nodes =
        [ ( (v, rhs)
          , keyOf v
          , [ nm
            | nm <- exprAllVarNames rhs ++ exprTypeVarNames rhs
            , Map.member nm groupNames
            ]
                ++ [ idName w
                   | (w, _) <- pairs
                   , w `elemVarSet` tyFvs
                   ]
                ++ tcDeps (nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs)
          )
        | (v, rhs) <- pairs
        , let tyFvs = tyCoVarsOfType (idType v)
        ]
    toBind (AcyclicSCC (v, rhs)) = Core.NonRec v rhs
    toBind (CyclicSCC ps) = Core.Rec ps

-- | Collect all module-qualified 'Id's referenced inside a Core expression.
exprGlobalIds :: Core.CoreExpr -> [Id]
exprGlobalIds = go
  where
    go (Core.Var v) = [v | isJust (nameModule_maybe (idName v))]
    go (Core.Lit _) = []
    go (Core.App f a) = go f ++ go a
    go (Core.Lam _ e) = go e
    go (Core.Let (Core.NonRec _ rhs) body) = go rhs ++ go body
    go (Core.Let (Core.Rec ps) body) = concatMap (go . snd) ps ++ go body
    go (Core.Case s _ _ alts) = go s ++ concatMap (\(Core.Alt _ _ rhs) -> go rhs) alts
    go (Core.Cast e _) = go e
    go (Core.Tick _ e) = go e
    go (Core.Type _) = []
    go (Core.Coercion _) = []
    go (Core.Pack _ _ e) = go e
    go (Core.Unpack _ _ scrut body) = go scrut ++ go body

{- | Topologically order top-level binding groups so every unpinned local
source-table function precedes any binding that mentions a Form A declaration
abstracting it, preserving original source order whenever unconstrained.
-}
orderBindsForSlots :: Fam.FamilyEnv -> Set.Set Name -> [Core.CoreBind] -> [Core.CoreBind]
orderBindsForSlots families pinned binds =
    let indexed = zip [0 :: Int ..] binds
        n = length binds
        bindPairs (Core.NonRec v rhs) = [(v, rhs)]
        bindPairs (Core.Rec ps) = ps
        ownerOf =
            Map.fromList
                [ (idName v, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                ]
        srcTcOwner =
            Map.fromList
                [ (tyConName tc, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                , Just tc <- [sourceTableId_maybe v]
                ]
        unpinnedSrcTcOwner =
            Map.fromList
                [ (tyConName tc, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                , not (idName v `Set.member` pinned)
                , Just tc <- [sourceTableId_maybe v]
                ]
        unpinnedOwnerOf =
            Map.fromList
                [ (idName v, i)
                | (i, b) <- indexed
                , (v, _) <- bindPairs b
                , not (idName v `Set.member` pinned)
                ]
        declTypes tc =
            map tyVarKind (tyConTyVars tc)
                ++ [tyConResKind tc]
                ++ if isTypeFamilyTyCon tc
                    then case Fam.lookupFamily families tc of
                        Right decl -> concat [coAxBranchRHS br : coAxBranchLHS br | (_, br) <- Fam.familyBranches decl]
                        Left _ -> lambdaDeclTypes families tc
                    else
                        if isNewTyCon tc
                            then [newTyConInstRhs tc (map R.TyVarTy (tyConTyVars tc))]
                            else
                                if isAlgTyCon tc
                                    then map (idType . dataConWorkId) (tyConDataCons tc)
                                    else []
        declTcs seen [] = seen
        declTcs seen (tc : rest)
            | tyConName tc `Map.member` seen = declTcs seen rest
            | otherwise =
                declTcs
                    (Map.insert (tyConName tc) tc seen)
                    (concatMap (nonDetEltsUniqSet . tyConsOfType) (declTypes tc) ++ rest)
        slotOwnersInTy t =
            let (tcApps, fvs, coTys) = typeSlotRefs t
                fromTcs = [j | (tc, _) <- tcApps, Just j <- [Map.lookup (tyConName tc) unpinnedSrcTcOwner]]
                fromVars = [j | v <- fvs, isId v, Just j <- [Map.lookup (idName v) unpinnedOwnerOf]]
             in fromTcs ++ fromVars ++ concatMap slotOwnersInTy coTys
        predsOf (i, b) =
            let ps = bindPairs b
                usedTcs =
                    concat
                        [ nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs ++ exprCoTyCons True rhs
                        | (v, rhs) <- ps
                        ]
                directVars = [j | (_, rhs) <- ps, nm <- exprAllVarNames rhs, Just j <- [Map.lookup nm ownerOf], j /= i]
                directTyVars = [j | (v, _) <- ps, w <- nonDetEltsUniqSet (tyCoVarsOfType (idType v)), Just j <- [Map.lookup (varName w) ownerOf], j /= i]
                directTcs = [j | tc <- usedTcs, Just j <- [Map.lookup (tyConName tc) srcTcOwner], j /= i]
                declSlots =
                    [ j
                    | tc <- Map.elems (declTcs Map.empty usedTcs)
                    , t <- declTypes tc
                    , j <- slotOwnersInTy t
                    , j /= i
                    ]
             in Set.fromList (directVars ++ directTyVars ++ directTcs ++ declSlots)
        predSets = [(i, predsOf ib) | ib@(i, _) <- indexed]
        inDeg0 = IntMap.fromList [(i, Set.size ps) | (i, ps) <- predSets]
        revEdges =
            IntMap.fromListWith
                (++)
                [(p, [i]) | (i, ps) <- predSets, p <- Set.toList ps]
        ready0 = Set.fromList [i | (i, deg) <- IntMap.toList inDeg0, deg == 0]
        kahn ready inDeg emitted acc
            | Set.null ready = reverse acc ++ [i | i <- [0 .. n - 1], not (i `Set.member` emitted)]
            | otherwise =
                let (i, ready1) = Set.deleteFindMin ready
                    (ready2, inDeg') =
                        foldl
                            ( \(rAcc, dAcc) nxt ->
                                let deg' = IntMap.findWithDefault 1 nxt dAcc - 1
                                    dAcc' = IntMap.insert nxt deg' dAcc
                                    rAcc' = if deg' == 0 then Set.insert nxt rAcc else rAcc
                                 in (rAcc', dAcc')
                            )
                            (ready1, inDeg)
                            (IntMap.findWithDefault [] i revEdges)
                 in kahn ready2 inDeg' (Set.insert i emitted) (i : acc)
        bindArr = IntMap.fromList indexed
     in [bindArr IntMap.! i | i <- kahn ready0 inDeg0 Set.empty []]

{- | The names of the members of the mutually recursive groups of a module
that have a member without a source table, of each local source-table
function reduced by an axiom coercion inside a declaration of the signature
('declCoRoots', Open Point 2a fast path), and of each local source-table
function in the reference component of these. The component links the
references of these definitions (in types, bodies and coercions) in both
directions. The functions in this set stay 'BDef' rows. See Note
[Transparent source-table rows], Note [Transparent groups], and Note
[Form A declarations over slots].
-}
pinnedSourceDefs :: Fam.FamilyEnv -> Map.Map Name (Id, Core.CoreExpr, Bool) -> Map.Map Name Id -> [Core.CoreBind] -> Set.Set Name
pinnedSourceDefs families localDefs localSourceTcs binds = reach Set.empty (opaqueGroupNames ++ declCoRoots)
  where
    groupPairs = [(v, rhs) | Core.Rec pairs@(_ : _ : _) <- binds, (v, rhs) <- pairs]
    groupNames = Set.fromList (map (idName . fst) groupPairs)
    -- A group with a member without a source table is not a transparent
    -- group. See Note [Transparent groups].
    opaqueGroupNames =
        [ idName v
        | Core.Rec pairs@(_ : _ : _) <- binds
        , not (all (isJust . sourceTableId_maybe . fst) pairs)
        , (v, _) <- pairs
        ]
    singlePairs = [(v, rhs) | (v, rhs, _) <- Map.elems localDefs, isJust (sourceTableId_maybe v)]
    nodes = Set.union groupNames (Set.fromList (map (idName . fst) singlePairs))
    nodeTcs =
        Map.union
            localSourceTcs
            (Map.fromList [(tyConName tc, v) | (v, _) <- groupPairs, Just tc <- [sourceTableId_maybe v]])
    refs v rhs =
        [ idName f
        | tc <- nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs ++ exprCoTyCons True rhs
        , Just f <- [Map.lookup (tyConName tc) nodeTcs]
        ]
            ++ [nm | nm <- exprAllVarNames rhs, nm `Set.member` nodes]
    links =
        Map.fromListWith
            (++)
            (concat [[(idName v, [r]), (r, [idName v])] | (v, rhs) <- singlePairs ++ groupPairs, r <- refs v rhs])
    reach seen [] = seen
    reach seen (nm : rest)
        | nm `Set.member` seen = reach seen rest
        | otherwise = reach (Set.insert nm seen) (Map.findWithDefault [] nm links ++ rest)
    -- See Note [Form A declarations over slots] (Open Point 2a fast path).
    declCoRoots =
        [ idName f
        | tc <- Map.elems (declTcs Map.empty (concat [nonDetEltsUniqSet (tyConsOfType (idType v)) ++ exprTyCons rhs ++ exprCoTyCons True rhs | (v, rhs) <- Core.flattenBinds binds]))
        , t <- declTypes tc
        , tc' <- typeCoRuleTyCons t
        , Just f <- [Map.lookup (tyConName tc') nodeTcs]
        ]
    declTcs seen [] = seen
    declTcs seen (tc : rest)
        | tyConName tc `Map.member` seen = declTcs seen rest
        | otherwise = declTcs (Map.insert (tyConName tc) tc seen) (concatMap (nonDetEltsUniqSet . tyConsOfType) (declTypes tc) ++ rest)
    declTypes tc =
        map tyVarKind (tyConTyVars tc)
            ++ [tyConResKind tc]
            ++ if isTypeFamilyTyCon tc
                then case Fam.lookupFamily families tc of
                    Right decl -> concat [coAxBranchRHS br : coAxBranchLHS br | (_, br) <- Fam.familyBranches decl]
                    Left _ -> lambdaDeclTypes families tc
                else
                    if isNewTyCon tc
                        then [newTyConInstRhs tc (map R.TyVarTy (tyConTyVars tc))]
                        else
                            if isAlgTyCon tc
                                then map (idType . dataConWorkId) (tyConDataCons tc)
                                else []

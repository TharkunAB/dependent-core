{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Least sound role inference for signatures of the second kernel. See
Note [Least sound role table].
-}
module DHCore.Dep.Roles (
    NotPhant (..),
    notPhantGe (..),
    roleGeRefl (..),
    roleGeTrans (..),
    RoleLe (..),
    ListLE (..),
    RolesLe,
    RoleTableLe,
    rolesLeRefl (..),
    rolesLeTrans (..),
    roleTableLeRefl (..),
    roleTableLeLookup (..),
    rolesOfLookup (..),
    revRolesLe (..),
    LeastRoles (..),
    HasLeastRoles (..),
    inferLeastRoles (..),
) where

import DHCore.Dep.Context (applyTyArgsAppend)
import DHCore.Dep.Sig
import DHCore.Dep.Syntax
import DHCore.Dep.Typing
import Data.Decision (Dec (..), Not, absurd)
import Data.Kind (Type)
import Data.Lattice.FixedPoint.Dependent (
    InvFiniteHeightSystem (..),
    IsInvLeastPrefixedPoint (..),
    ListLE (..),
    invLeastPrefixedPoint,
    listDecEqLe,
    listLERefl,
    listLETrans,
    listSlack (..),
    listSlackLe,
    listSlackStrict,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Order.Dependent (LE (..), LTNat)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import GHC.List (List)
import GHC.Tuple (Tuple2)

{- Note [Least sound role table]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'RCCon' existentially packs a sound role table ('RolesSig sig rt'). Two
'RCCon' nodes in one representational coercion can pick different sound
role tables, so completeness ('DHCore.Dep.Complete.completeR') needs one
sound role table @rt@ that is at most every sound role table of @sig@
(under @RPhant <= RRep <= RNom@).

'inferLeastRoles' constructs such a table for every well-formed signature
('WfSig sig'). It starts from all-phantom roles ('initRoles') and iterates
one monotone demand pass ('stepDecls') bounded by the total distance to
all-nominal ('tableSlack'). Each pass keeps @rt <= rt'@ for every sound
@rt'@ ('stepDeclsLe'), and a fixed point (or zero slack) satisfies
'RolesSig' ('stepDeclsOk').

Every declaration works in standard de Bruijn telescope order: 'bumpKinds'
walks the parameter kinds in source order while accumulating the reversed
parameter roles, bumping earlier parameters mentioned in later parameter
kinds to 'RNom' (matching GHC's @irTcTyVars@); 'bumpSlots' walks each
constructor telescope with a depth counter @d@ for bound existentials
('SEx', matching @irExTyVars@) and bound value fields ('SField',
matching @ir_fields@); then 'stepDecl' reverses the bumped roles back to
source order.
-}

-- | Preorder view of 'RoleGe' (@RoleLe a b@ means @a <= b@).
type RoleLe :: Role -> Role -> Type
data RoleLe a b where
    MkRoleLe :: RoleGe b a -> RoleLe a b

-- | Pointwise order on role lists: @RolesLe small big@ means @big >= small@.
type RolesLe = ListLE RoleLe

-- | Pointwise order on role tables: @RoleTableLe small big@ means @big >= small@.
type RoleTableLe = ListLE RolesLe

-- | A role table @rt@ that is sound for @sig@ and at most every sound role table.
type LeastRoles :: Sig -> RoleTable -> Type
data LeastRoles sig rt where
    MkLeastRoles ::
        RolesSig sig rt ->
        (forall rt'. RolesSig sig rt' -> RoleTableLe rt rt') ->
        LeastRoles sig rt

-- | Existential package of a least sound role table for @sig@.
type HasLeastRoles :: Sig -> Type
data HasLeastRoles sig where
    HasLeastRoles :: foreach (rt :: RoleTable) -> LeastRoles sig rt -> HasLeastRoles sig

-- | Reflexivity of 'RoleGe'.
roleGeRefl :: foreach (r :: Role) -> RoleGe r r
roleGeRefl RPhant = RGPhant
roleGeRefl RRep = RGRep
roleGeRefl RNom = RGNom

-- | Transitivity of 'RoleGe'.
roleGeTrans :: RoleGe r3 r2 -> RoleGe r2 r1 -> RoleGe r3 r1
roleGeTrans _ RGPhant = RGPhant
roleGeTrans RGRep RGRep = RGRep
roleGeTrans RGNom _ = RGNom

-- | Monotonicity of 'composeRole' in both arguments.
composeRoleMono ::
    RoleGe req2 req1 ->
    RoleGe r2 r1 ->
    RoleGe (composeRole req2 r2) (composeRole req1 r1)
composeRoleMono RGPhant _ = RGPhant
composeRoleMono RGRep ge = ge
composeRoleMono RGNom _ = RGNom

-- | Reflexivity of 'RolesLe'.
rolesLeRefl :: foreach (rs :: List Role) -> RolesLe rs rs
rolesLeRefl = listLERefl (\r -> MkRoleLe (roleGeRefl r))

-- | Transitivity of 'RolesLe'.
rolesLeTrans :: RolesLe a b -> RolesLe b c -> RolesLe a c
rolesLeTrans = listLETrans (\(MkRoleLe g1) (MkRoleLe g2) -> MkRoleLe (roleGeTrans g2 g1))

-- | Reflexivity of 'RoleTableLe'.
roleTableLeRefl :: foreach (rt :: RoleTable) -> RoleTableLe rt rt
roleTableLeRefl = listLERefl rolesLeRefl

-- | Lookup in a 'RoleTableLe' relation gives 'RolesLe' at @rolesOf@.
roleTableLeLookup ::
    foreach (rt1 :: RoleTable) (d :: Nat) ->
    RoleTableLe rt1 rt2 ->
    Lookup rt2 d rs2 ->
    RolesLe (rolesOf rt1 d) rs2
roleTableLeLookup [] _ ListLENil l = case l of {}
roleTableLeLookup (_ : _) Zero (ListLECons le _) LHere = le
roleTableLeLookup (_ : rt1) (Succ d) (ListLECons _ rest) (LThere l) = roleTableLeLookup rt1 d rest l

-- | 'rolesOf' agrees with 'Lookup'.
rolesOfLookup :: foreach (rt :: RoleTable) -> Lookup rt d rs -> rolesOf rt d :~: rs
rolesOfLookup [] l = case l of {}
rolesOfLookup (_ : _) LHere = Refl
rolesOfLookup (_ : rt) (LThere l) = rolesOfLookup rt l

-- | Append two role lists.
appendRoles :: List Role -> List Role -> List Role
appendRoles [] ys = ys
appendRoles (r : rs) ys = r : appendRoles rs ys

-- | Empty list is a right unit of 'appendRoles' on a retained list.
appendRolesNil :: foreach (rs :: List Role) -> appendRoles rs [] :~: rs
appendRolesNil [] = Refl
appendRolesNil (_ : rs) = case appendRolesNil rs of
    Refl -> Refl

-- | Reverse-append involution on a retained list.
revAppendRolesInvol ::
    forall ys zs.
    foreach (xs :: List Role) ->
    revAppendRoles (revAppendRoles xs ys) zs :~: revAppendRoles ys (appendRoles xs zs)
revAppendRolesInvol [] = Refl
revAppendRolesInvol (r : xs) = revAppendRolesInvol @(r : ys) @zs xs

-- | 'revRoles' is an involution on a retained list.
revRolesInvol :: foreach (rs :: List Role) -> revRoles (revRoles rs) :~: rs
revRolesInvol rs = case revAppendRolesInvol @[] @[] rs of
    Refl -> appendRolesNil rs

-- | Empty list is a right unit of 'appendRoles' from 'RolesLe' (no retained list needed).
appendRolesNilR :: RolesLe xs1 xs2 -> appendRoles xs2 [] :~: xs2
appendRolesNilR ListLENil = Refl
appendRolesNilR (ListLECons _ rest) = case appendRolesNilR rest of
    Refl -> Refl

-- | Reverse-append involution on the right side of 'RolesLe' (no retained list needed).
revAppendRolesInvolR ::
    forall ys zs xs1 xs2.
    RolesLe xs1 xs2 ->
    revAppendRoles (revAppendRoles xs2 ys) zs :~: revAppendRoles ys (appendRoles xs2 zs)
revAppendRolesInvolR ListLENil = Refl
revAppendRolesInvolR (ListLECons (_ :: RoleLe x y) rest) = revAppendRolesInvolR @(y : ys) @zs rest

-- | 'revRoles' is an involution on the right side of 'RolesLe'.
revRolesInvolR :: RolesLe rs1 rs2 -> revRoles (revRoles rs2) :~: rs2
revRolesInvolR le = case revAppendRolesInvolR @[] @[] le of
    Refl -> appendRolesNilR le

-- | 'revAppendRoles' preserves 'RolesLe'.
revAppendRolesLe :: RolesLe xs1 xs2 -> RolesLe acc1 acc2 -> RolesLe (revAppendRoles xs1 acc1) (revAppendRoles xs2 acc2)
revAppendRolesLe ListLENil acc = acc
revAppendRolesLe (ListLECons le rest) acc = revAppendRolesLe rest (ListLECons le acc)

-- | 'revRoles' preserves 'RolesLe'.
revRolesLe :: RolesLe rs1 rs2 -> RolesLe (revRoles rs1) (revRoles rs2)
revRolesLe le = revAppendRolesLe le ListLENil

-- | Upper bound of two roles.
maxRole :: Role -> Role -> Role
maxRole RPhant r = r
maxRole RRep RPhant = RRep
maxRole RRep RRep = RRep
maxRole RRep RNom = RNom
maxRole RNom _ = RNom

-- | @maxRole a b >= a@.
maxRoleGeL :: foreach (a :: Role) (b :: Role) -> RoleGe (maxRole a b) a
maxRoleGeL RPhant _ = RGPhant
maxRoleGeL RRep RPhant = RGRep
maxRoleGeL RRep RRep = RGRep
maxRoleGeL RRep RNom = RGNom
maxRoleGeL RNom _ = RGNom

-- | @maxRole a b >= b@.
maxRoleGeR :: foreach (a :: Role) (b :: Role) -> RoleGe (maxRole a b) b
maxRoleGeR RPhant r = roleGeRefl r
maxRoleGeR RRep RPhant = RGPhant
maxRoleGeR RRep RRep = RGRep
maxRoleGeR RRep RNom = RGNom
maxRoleGeR RNom _ = RGNom

-- | Least upper bound property of 'maxRole'.
maxRoleLub :: foreach (a :: Role) (b :: Role) -> RoleGe c a -> RoleGe c b -> RoleGe c (maxRole a b)
maxRoleLub RPhant _ _ gb = gb
maxRoleLub RRep RPhant ga _ = ga
maxRoleLub RRep RRep ga _ = ga
maxRoleLub RRep RNom _ gb = gb
maxRoleLub RNom _ ga _ = ga

-- | Prepend @d@ nominal roles to a role list.
prependNom :: Nat -> List Role -> List Role
prependNom Zero rs = rs
prependNom (Succ d) rs = RNom : prependNom d rs

-- | Initial all-phantom role list for parameter kinds.
initParams :: List Kind -> List Role
initParams [] = []
initParams (_ : ks) = RPhant : initParams ks

-- | Initial all-phantom role list for one declaration.
initDecl :: Decl -> List Role
initDecl (MkFamilyDecl ks _ _) = nominalParams ks
initDecl (MkIdxFamilyDecl ks _ _ _) = nominalParams ks
initDecl (MkDecl ks _) = initParams ks
initDecl (MkCoDecl ks _) = initParams ks
initDecl (MkNewDecl ks _) = initParams ks

-- | Initial all-phantom role table for a signature.
initRoles :: Sig -> RoleTable
initRoles [] = []
initRoles (d : ds) = initDecl d : initRoles ds

-- | Bump the role at index @p@ of @rs@ to at least @req@.
bumpAt :: Nat -> Role -> List Role -> List Role
bumpAt p req rs = case rs of
    [] -> []
    r : rest -> case p of
        Zero -> maxRole r req : rest
        Succ i -> r : bumpAt i req rest

-- | Bump parameter @x - d@ of @rs@ to at least @req@, if @x >= d@.
bumpVar :: Nat -> Nat -> Role -> List Role -> List Role
bumpVar Zero p req rs = bumpAt p req rs
bumpVar (Succ _) Zero _ rs = rs
bumpVar (Succ d) (Succ x) req rs = bumpVar d x req rs

-- | Bump parameter roles for demands in a type at outer demand @req@.
bumpTy :: RoleTable -> Nat -> Ty -> Role -> List Role -> List Role
bumpTy _ _ _ RPhant rs = rs
bumpTy rt d t RRep rs = bumpTyAct rt d t RRep rs
bumpTy rt d t RNom rs = bumpTyAct rt d t RNom rs

-- | Bump parameter roles for nominal demands inside a kind.
bumpKind :: RoleTable -> Nat -> Kind -> List Role -> List Role
bumpKind rt d (KTy KClassSort h) rs = bumpTy rt d h RNom rs
bumpKind rt d (KTy (KClassVal h) a) rs = bumpTy rt d a RNom (bumpTy rt d h RNom rs)
bumpKind rt d (KFun m k1 k2) rs = bumpTy rt d m RNom (bumpKind rt (Succ d) k2 (bumpKind rt d k1 rs))
bumpKind rt d (KCoFun t1 t2 k) rs = bumpKind rt (Succ d) k (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))

-- | Result of walking a curried application spine for role demands.
data BumpSpineRes = MkBumpSpine (Maybe (List Role)) (List Role)

-- | Extract the bumped roles from a 'BumpSpineRes'.
bumpSpineRoles :: BumpSpineRes -> List Role
bumpSpineRoles (MkBumpSpine _ rs) = rs

-- | Extend a spine walk across one curried type application argument.
bumpAppStep :: RoleTable -> Nat -> Ty -> Role -> BumpSpineRes -> BumpSpineRes
bumpAppStep rt d a req (MkBumpSpine (Just (r : drs)) rs1) =
    MkBumpSpine (Just drs) (bumpTy rt d a (composeRole req r) rs1)
bumpAppStep rt d a req (MkBumpSpine (Just []) rs1) =
    MkBumpSpine (Just []) (bumpTy rt d a (composeRole req RNom) rs1)
bumpAppStep rt d a req (MkBumpSpine Nothing rs1) =
    MkBumpSpine Nothing (bumpTy rt d a (composeRole req RNom) rs1)

-- | Walk a curried type spine at a non-phantom demand, tracking remaining constructor roles.
bumpApp :: RoleTable -> Nat -> Ty -> Role -> List Role -> BumpSpineRes
bumpApp _ d (TVar x) req rs = MkBumpSpine Nothing (bumpVar d x req rs)
bumpApp _ _ TSort _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TTypeHead _ r) _ rs = MkBumpSpine Nothing (bumpTy rt d r RNom rs)
bumpApp _ _ TLevity _ rs = MkBumpSpine Nothing rs
bumpApp _ _ (TLevVal _) _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TRuntimeRep _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TRepBoxed l) _ rs = MkBumpSpine Nothing (bumpTy rt d l RNom rs)
bumpApp _ _ (TRepScalar _) _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TRepTuple reps) _ rs = MkBumpSpine Nothing (bumpTys rt d reps RNom rs)
bumpApp rt d (TRepSum reps) _ rs = MkBumpSpine Nothing (bumpTys rt d reps RNom rs)
bumpApp rt d (TStatePrim s) _ rs = MkBumpSpine Nothing (bumpTy rt d s RNom rs)
bumpApp rt d (TUnboxedTuple reps ts) req rs = MkBumpSpine Nothing (bumpTys rt d ts req (bumpTys rt d reps RNom rs))
bumpApp rt d (TUnboxedSum reps ts) req rs = MkBumpSpine Nothing (bumpTys rt d ts req (bumpTys rt d reps RNom rs))
bumpApp rt d (TArr _ m mp h1 h2 a b) req rs =
    MkBumpSpine Nothing (bumpTy rt d h2 RNom (bumpTy rt d h1 RNom (bumpTy rt d mp RNom (bumpTy rt d m RNom (bumpTy rt d b req (bumpTy rt d a req rs))))))
bumpApp rt d (TAll _ m k b) req rs = MkBumpSpine Nothing (bumpTy rt d m RNom (bumpTy rt (Succ d) b req (bumpKind rt d k rs)))
bumpApp rt d (TExists _ k b) req rs = MkBumpSpine Nothing (bumpTy rt (Succ d) b req (bumpKind rt d k rs))
bumpApp rt d (TPi _ _ mp a b) req rs = MkBumpSpine Nothing (bumpTy rt d mp RNom (bumpTy rt (Succ d) b req (bumpTy rt d a RNom rs)))
bumpApp rt d (TCoArr k1 k2 t1 t2 b) req rs =
    MkBumpSpine Nothing (bumpTy rt (Succ d) b req (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom (bumpKind rt d k2 (bumpKind rt d k1 rs)))))
bumpApp rt d (TCoArrR t1 t2 b) req rs =
    MkBumpSpine Nothing (bumpTy rt (Succ d) b req (bumpTy rt d t2 req (bumpTy rt d t1 req rs)))
bumpApp _ _ TMatchability _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TMultiplicity _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TMultOne _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TMultMany _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TMultMul p q) _ rs = MkBumpSpine Nothing (bumpTy rt d q RNom (bumpTy rt d p RNom rs))
bumpApp _ _ TSize _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TExtSize _ rs = MkBumpSpine Nothing rs
bumpApp _ _ TSize0 _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TSizeUp i) _ rs = MkBumpSpine Nothing (bumpTy rt d i RNom rs)
bumpApp rt d (TSizeMax i j) _ rs = MkBumpSpine Nothing (bumpTy rt d j RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeFin i) _ rs = MkBumpSpine Nothing (bumpTy rt d i RNom rs)
bumpApp _ _ TSizeInfty _ rs = MkBumpSpine Nothing rs
bumpApp rt d (TSizeLt _ i j) _ rs = MkBumpSpine Nothing (bumpTy rt d j RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeLe _ i j) _ rs = MkBumpSpine Nothing (bumpTy rt d j RNom (bumpTy rt d i RNom rs))
bumpApp rt d (TSizeSub a b) _ rs = MkBumpSpine Nothing (bumpTy rt d b RNom (bumpTy rt d a RNom rs))
bumpApp rt d (TDelayed _ mf i f) _ rs = MkBumpSpine Nothing (bumpTy rt d f RNom (bumpTy rt d i RNom (bumpTy rt d mf RNom rs)))
bumpApp rt d (TSizeArr p b) req rs = MkBumpSpine Nothing (bumpTy rt d b req (bumpTy rt d p RNom rs))
bumpApp rt d (TCApp f _) req rs = MkBumpSpine Nothing (bumpTy rt d f req rs)
bumpApp rt d (TSolo a) req rs = MkBumpSpine Nothing (bumpTy rt d a req rs)
bumpApp _ _ (TPrim _) _ rs = MkBumpSpine Nothing rs
bumpApp rt _ (TCon dc) _ rs = MkBumpSpine (Just (rolesOf rt dc)) rs
bumpApp rt d (TApp f a) req rs = bumpAppStep rt d a req (bumpApp rt d f req rs)
bumpApp rt d (TCast t _) req rs = MkBumpSpine Nothing (bumpTy rt d t req rs)
bumpApp rt d (TFam _ args) _ rs = MkBumpSpine Nothing (bumpTys rt d args RNom rs)
bumpApp rt d (TPro _ _ ts fs) _ rs =
    MkBumpSpine Nothing (bumpTys rt d fs RNom (bumpTys rt d ts RNom rs))
bumpApp rt d (THidden e) _ rs = MkBumpSpine Nothing (bumpExpr rt d e rs)
bumpApp rt d (TTm e) _ rs = MkBumpSpine Nothing (bumpExpr rt d e rs)

-- | 'bumpTy' at a non-phantom demand.
bumpTyAct :: RoleTable -> Nat -> Ty -> Role -> List Role -> List Role
bumpTyAct rt d t req rs = bumpSpineRoles (bumpApp rt d t req rs)

-- | 'bumpTy' on a list of types at one demand.
bumpTys :: RoleTable -> Nat -> List Ty -> Role -> List Role -> List Role
bumpTys _ _ [] _ rs = rs
bumpTys rt d (u : us) req rs = bumpTys rt d us req (bumpTy rt d u req rs)

-- | Bump parameter roles for nominal demands inside a directed sub-multiplicity witness.
bumpSubMult :: RoleTable -> Nat -> SubMultCo -> List Role -> List Role
bumpSubMult _ _ (SMCoRefl _) rs = rs
bumpSubMult rt d (SMCoOne _ mf w ha hb a b) rs =
    bumpTy rt d b RNom (bumpTy rt d a RNom (bumpTy rt d hb RNom (bumpTy rt d ha RNom (bumpTy rt d w RNom (bumpTy rt d mf RNom rs)))))
bumpSubMult rt d (SMCoArr _ mf mp ha hb c1 c2) rs =
    bumpSubMult rt d c2 (bumpSubMult rt d c1 (bumpTy rt d hb RNom (bumpTy rt d ha RNom (bumpTy rt d mp RNom (bumpTy rt d mf RNom rs)))))
bumpSubMult rt d (SMCoAll _ mf k c) rs =
    bumpSubMult rt (Succ d) c (bumpKind rt d k (bumpTy rt d mf RNom rs))
bumpSubMult rt d (SMCoPi _ _ mp a c) rs =
    bumpSubMult rt (Succ d) c (bumpTy rt d a RNom (bumpTy rt d mp RNom rs))
bumpSubMult rt d (SMCoTrans c1 c2) rs =
    bumpSubMult rt d c2 (bumpSubMult rt d c1 rs)

-- | Bump parameter roles for nominal demands inside a size-subtyping witness.
bumpSizeSub :: RoleTable -> Nat -> SizeSubEv -> List Role -> List Role
bumpSizeSub _ d (SSubVar x) rs = bumpVar d x RNom rs
bumpSizeSub rt d (SubCast c _) rs = bumpSizeSub rt d c rs
bumpSizeSub rt d (SubRefl a) rs = bumpTy rt d a RNom rs
bumpSizeSub rt d (SubTrans s1 s2) rs = bumpSizeSub rt d s2 (bumpSizeSub rt d s1 rs)
bumpSizeSub rt d (SubFun _ mf mp s1 s2) rs =
    bumpSizeSub rt d s2 (bumpSizeSub rt d s1 (bumpTy rt d mp RNom (bumpTy rt d mf RNom rs)))
bumpSizeSub rt d (SubDelay _ i k f h _ pw) rs =
    bumpSizeSub rt (Succ (Succ d)) pw (bumpTy rt d h RNom (bumpTy rt d f RNom (bumpTy rt d k RNom (bumpTy rt d i RNom rs))))
bumpSizeSub rt d (SubCov _ _ pre post i j _) rs =
    bumpTy rt d j RNom (bumpTy rt d i RNom (bumpTys rt d post RNom (bumpTys rt d pre RNom rs)))
bumpSizeSub rt d (SubContra _ _ pre post i j _) rs =
    bumpTy rt d j RNom (bumpTy rt d i RNom (bumpTys rt d post RNom (bumpTys rt d pre RNom rs)))

-- | Bump parameter roles for nominal demands inside a coinductive continuity target.
bumpCloseCo :: RoleTable -> Nat -> CloseCoTarget -> List Role -> List Role
bumpCloseCo rt d (CCTCon _ pre post _) rs =
    bumpTys rt d post RNom (bumpTys rt d pre RNom rs)
bumpCloseCo rt d (CCTDelay mf fn) rs = bumpTy rt d fn RNom (bumpTy rt d mf RNom rs)
bumpCloseCo rt d (CCTArr _ mf mp a tgt) rs =
    bumpCloseCo rt d tgt (bumpTy rt d a RNom (bumpTy rt d mp RNom (bumpTy rt d mf RNom rs)))

-- | Bump parameter roles for nominal demands inside role-tagged arguments.
bumpRArgs :: RoleTable -> Nat -> List RArg -> List Role -> List Role
bumpRArgs _ _ [] rs = rs
bumpRArgs rt d (RANom _ : rest) rs = bumpRArgs rt d rest rs
bumpRArgs rt d (RARep r : rest) rs = bumpRArgs rt d rest (bumpRCo rt d r rs)
bumpRArgs rt d (RAPhant t1 t2 : rest) rs =
    bumpRArgs rt d rest (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))
bumpRArgs rt d (RASizeOrd _ : rest) rs = bumpRArgs rt d rest rs
bumpRArgs rt d (RASizeSub sc : rest) rs = bumpRArgs rt d rest (bumpSizeSub rt d sc rs)

-- | Bump parameter roles for nominal demands inside a representational coercion.
bumpRCo :: RoleTable -> Nat -> RCo -> List Role -> List Role
bumpRCo rt d (RCoRefl t) rs = bumpTy rt d t RNom rs
bumpRCo _ d (RCoVar x) rs = bumpVar d x RNom rs
bumpRCo rt d (RCoRCoArrR r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoRCoArrL r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoSym r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoTrans r1 r2) rs = bumpRCo rt d r2 (bumpRCo rt d r1 rs)
bumpRCo _ _ (RCoSub _) rs = rs
bumpRCo rt d (RCoNew _ ts) rs = bumpTys rt d ts RNom rs
bumpRCo rt d (RCoArr _ mf _ r1 r2) rs = bumpRCo rt d r2 (bumpRCo rt d r1 (bumpTy rt d mf RNom rs))
bumpRCo rt d (RCoAll _ mf k r) rs = bumpRCo rt (Succ d) r (bumpKind rt d k (bumpTy rt d mf RNom rs))
bumpRCo rt d (RCoAllD _ _ _ rb) rs = bumpRCo rt (Succ d) rb rs
bumpRCo rt d (RCoExists _ r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoReplay _ _ orig cur) rs = bumpExpr rt d cur (bumpExpr rt d orig rs)
bumpRCo rt d (RCoPackPush _ _ pkg co) rs = bumpRCo rt d co (bumpExpr rt d pkg rs)
bumpRCo rt d (RCoPi _ _ _ mp a r) rs = bumpRCo rt (Succ d) r (bumpTy rt d a RNom (bumpTy rt d mp RNom rs))
bumpRCo rt d (RCoPiD _ _ _ _ _ c2) rs = bumpRCo rt (Succ d) c2 rs
bumpRCo rt d (RCoCon _ rargs) rs = bumpRArgs rt d rargs rs
bumpRCo rt d (RCoApp r _) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoFunDom r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoFunInst r e) rs = bumpExpr rt d e (bumpRCo rt d r rs)
bumpRCo rt d (RCoDom r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoCod r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoSoloField r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoInst r t) rs = bumpTy rt d t RNom (bumpRCo rt d r rs)
bumpRCo rt d (RCoInstK r t) rs = bumpTy rt d t RNom (bumpRCo rt d r rs)
bumpRCo rt d (RCoInstArr r t) rs = bumpTy rt d t RNom (bumpRCo rt d r rs)
bumpRCo rt d (RCoPiDom r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoInstR r e) rs = bumpExpr rt d e (bumpRCo rt d r rs)
bumpRCo rt d (RCoCoInst r _) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoRCoInst r1 r2) rs = bumpRCo rt d r2 (bumpRCo rt d r1 rs)
bumpRCo rt d (RCoField _ _ xs kos es r) rs =
    bumpRCo rt d r (bumpExprs rt d es (bumpRArgs rt d kos (bumpTys rt d xs RNom rs)))
bumpRCo rt d (RCoSizeArr _ r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoSizeArrCod r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoUTuple reps rcos) rs = bumpRCos rt d rcos (bumpTys rt d reps RNom rs)
bumpRCo rt d (RCoUTupleElem _ r) rs = bumpRCo rt d r rs
bumpRCo rt d (RCoUSum reps rcos) rs = bumpRCos rt d rcos (bumpTys rt d reps RNom rs)
bumpRCo rt d (RCoUSumElem _ r) rs = bumpRCo rt d r rs

-- | 'bumpRCo' on a list of representational coercions.
bumpRCos :: RoleTable -> Nat -> List RCo -> List Role -> List Role
bumpRCos _ _ [] rs = rs
bumpRCos rt d (r : rcos) rs = bumpRCos rt d rcos (bumpRCo rt d r rs)

-- | Bump parameter roles for nominal demands of variables and annotations in an expression.
bumpExpr :: RoleTable -> Nat -> Expr -> List Role -> List Role
bumpExpr _ _ (EMatch _) rs = rs
bumpExpr _ _ EMultOne rs = rs
bumpExpr _ _ EMultMany rs = rs
bumpExpr rt d (EMultMul p q) rs = bumpExpr rt d q (bumpExpr rt d p rs)
bumpExpr _ _ ESize0 rs = rs
bumpExpr rt d (ESizeUp i) rs = bumpExpr rt d i rs
bumpExpr rt d (ESizeMax i j) rs = bumpExpr rt d j (bumpExpr rt d i rs)
bumpExpr rt d (ESizeFin i) rs = bumpExpr rt d i rs
bumpExpr _ _ ESizeInfty rs = rs
bumpExpr _ d (EVar x) rs = bumpVar d x RNom rs
bumpExpr rt d (ELam _ mp a b) rs = bumpExpr rt (Succ d) b (bumpTy rt d a RNom (bumpTy rt d mp RNom rs))
bumpExpr rt d (ELamR _ _ mp a b) rs = bumpExpr rt (Succ d) b (bumpTy rt d a RNom (bumpTy rt d mp RNom rs))
bumpExpr rt d (ESolo e) rs = bumpExpr rt d e rs
bumpExpr rt d (ECaseSolo e arm) rs = bumpExpr rt d arm (bumpExpr rt d e rs)
bumpExpr rt d (EIntAdd _ f a) rs = bumpExpr rt d a (bumpExpr rt d f rs)
bumpExpr rt d (EPrimOp1 _ _ a) rs = bumpExpr rt d a rs
bumpExpr rt d (EPrimOp2 _ _ a b) rs = bumpExpr rt d b (bumpExpr rt d a rs)
bumpExpr rt d (EUTuple reps ts es) rs = bumpExprs rt d es (bumpTys rt d ts RNom (bumpTys rt d reps RNom rs))
bumpExpr rt d (ECaseUTuple e r arm) rs = bumpExpr rt d arm (bumpTy rt d r RNom (bumpExpr rt d e rs))
bumpExpr rt d (EUSum reps ts _ e) rs = bumpExpr rt d e (bumpTys rt d ts RNom (bumpTys rt d reps RNom rs))
bumpExpr rt d (ECaseUSum e r arms) rs = bumpExprs rt d arms (bumpTy rt d r RNom (bumpExpr rt d e rs))
bumpExpr rt d (EApp f a) rs = bumpExpr rt d a (bumpExpr rt d f rs)
bumpExpr rt d (ETLam _ k b) rs = bumpExpr rt (Succ d) b (bumpKind rt d k rs)
bumpExpr rt d (ETApp e t) rs = bumpTy rt d t RNom (bumpExpr rt d e rs)
bumpExpr rt d (ECoLam t1 t2 b) rs = bumpExpr rt (Succ d) b (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))
bumpExpr rt d (ECoLamR t1 t2 b) rs = bumpExpr rt (Succ d) b (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs))
bumpExpr rt d (ECoApp f _) rs = bumpExpr rt d f rs
bumpExpr rt d (ECoAppR f _) rs = bumpExpr rt d f rs
bumpExpr rt d (ECast e _) rs = bumpExpr rt d e rs
bumpExpr rt d (ECastR e rco) rs = bumpRCo rt d rco (bumpExpr rt d e rs)
bumpExpr rt d (ESubMult e sc) rs = bumpSubMult rt d sc (bumpExpr rt d e rs)
bumpExpr rt d (EPack sc w e) rs = bumpExpr rt d e (bumpTy rt d w RNom (bumpTy rt d sc RNom rs))
bumpExpr rt d (EUnpack mp sc p _ b) rs =
    bumpExpr rt (Succ (Succ d)) b (bumpExpr rt d p (bumpTy rt d sc RNom (bumpTy rt d mp RNom rs)))
bumpExpr rt d (EObservedField _ cur term) rs = bumpExpr rt d term (bumpExpr rt d cur rs)
bumpExpr rt d (EPrivateField sc orig cur) rs = bumpExpr rt d cur (bumpExpr rt d orig (bumpTy rt d sc RNom rs))
bumpExpr rt d (EObservedCase sc p q r arms) rs =
    bumpExprs rt (Succ (Succ d)) arms (bumpTy rt d r RNom (bumpExpr rt d q (bumpExpr rt d p (bumpTy rt d sc RNom rs))))
bumpExpr rt d (EUnpackNested sc p r arms) rs =
    bumpExprs rt (Succ (Succ d)) arms (bumpTy rt d r RNom (bumpExpr rt d p (bumpTy rt d sc RNom rs)))
bumpExpr rt d (EUnpackCase sc p r arms) rs =
    bumpExprs rt (Succ d) arms (bumpTy rt d r RNom (bumpExpr rt d p (bumpTy rt d sc RNom rs)))
bumpExpr rt d (EUnpackPack mp sc w e body) rs =
    bumpExpr rt (Succ (Succ d)) body (bumpExpr rt d e (bumpTy rt d w RNom (bumpTy rt d sc RNom (bumpTy rt d mp RNom rs))))
bumpExpr rt d (ECon _ _ ts _ xs _ es) rs =
    bumpExprs rt d es (bumpTys rt d xs RNom (bumpTys rt d ts RNom rs))
bumpExpr rt d (ECaseMatch e r m u) rs =
    bumpExpr rt d u (bumpExpr rt d m (bumpTy rt d r RNom (bumpExpr rt d e rs)))
bumpExpr rt d (ECaseLit e r _ alts def) rs =
    bumpExpr rt (Succ d) def (bumpExprs rt (Succ d) alts (bumpTy rt d r RNom (bumpExpr rt d e rs)))
bumpExpr rt d (ECase q e r alts) rs =
    bumpExprs rt d alts (bumpTy rt d r RNom (bumpExpr rt d e (bumpTy rt d q RNom rs)))
bumpExpr rt d (ECaseR q i e _ r alts) rs =
    bumpExprs rt d alts (bumpTy rt d r RNom (bumpExpr rt d e (bumpTy rt d i RNom (bumpTy rt d q RNom rs))))
bumpExpr rt d (ELet mp ty a b) rs =
    bumpExpr rt (Succ d) b (bumpExpr rt d a (bumpTy rt d ty RNom (bumpTy rt d mp RNom rs)))
bumpExpr rt d (EFix a e) rs = bumpExpr rt (Succ d) e (bumpTy rt d a RNom rs)
bumpExpr rt d (ETy t) rs = bumpTy rt d t RNom rs
bumpExpr _ _ (ELit _) rs = rs
bumpExpr rt d (EAbsurd r _) rs = bumpTy rt d r RNom rs
bumpExpr rt d (ESizeOrdLam p b) rs = bumpExpr rt (Succ d) b (bumpTy rt d p RNom rs)
bumpExpr rt d (ESizeSubLam a b0 b) rs = bumpExpr rt (Succ d) b (bumpTy rt d b0 RNom (bumpTy rt d a RNom rs))
bumpExpr rt d (ESizeOrdApp f _) rs = bumpExpr rt d f rs
bumpExpr rt d (ESizeSubApp f _) rs = bumpExpr rt d f rs
bumpExpr rt d (EDelay _ i f g) rs = bumpExpr rt d g (bumpTy rt d f RNom (bumpTy rt d i RNom rs))
bumpExpr rt d (EForce j _ e) rs = bumpTy rt d j RNom (bumpExpr rt d e rs)
bumpExpr rt d (ECoerceSize e sc) rs = bumpSizeSub rt d sc (bumpExpr rt d e rs)
bumpExpr rt d (ECloseCo tgt body) rs = bumpExpr rt (Succ d) body (bumpCloseCo rt d tgt rs)

-- | 'bumpExpr' on a list of expressions.
bumpExprs :: RoleTable -> Nat -> List Expr -> List Role -> List Role
bumpExprs _ _ [] rs = rs
bumpExprs rt d (e : es) rs = bumpExprs rt d es (bumpExpr rt d e rs)

{- | Walk parameter kinds in source order, bumping earlier parameters mentioned
in later parameter kinds to 'RNom' and accumulating the reversed role list.
-}
bumpKinds :: RoleTable -> List Kind -> List Role -> List Role -> List Role
bumpKinds _ [] _ rsRev = rsRev
bumpKinds _ (_ : _) [] rsRev = rsRev
bumpKinds rt (k : ks) (r : rs) rsRev = bumpKinds rt ks rs (r : bumpKind rt Zero k rsRev)

{- | Bump reversed parameter roles across a constructor telescope at depth @d@
of bound existentials and retained fields.
-}
bumpSlots :: RoleTable -> Nat -> List Slot -> List Role -> List Role
bumpSlots _ _ [] rs = rs
bumpSlots rt d (SEx k : slots) rs = bumpSlots rt (Succ d) slots (bumpKind rt d k rs)
bumpSlots rt d (SEq k1 k2 (MkEqn l r) : slots) rs =
    bumpSlots rt (Succ d) slots (bumpTy rt d r RNom (bumpTy rt d l RNom (bumpKind rt d k2 (bumpKind rt d k1 rs))))
bumpSlots rt d (SEqR (MkEqn l r) : slots) rs = bumpSlots rt d slots (bumpTy rt d r RRep (bumpTy rt d l RRep rs))
bumpSlots rt d (SPrimField _ : slots) rs = bumpSlots rt d slots rs
bumpSlots rt d (SSizeOrd _ _ l r : slots) rs = bumpSlots rt d slots (bumpTy rt d r RNom (bumpTy rt d l RNom rs))
bumpSlots rt d (SField mp f : slots) rs = bumpSlots rt (Succ d) slots (bumpTy rt d f (fieldSlotRole slots) (bumpTy rt d mp RNom rs))

-- | 'bumpSlots' on one constructor.
bumpCon :: RoleTable -> Con -> List Role -> List Role
bumpCon rt (MkCon slots) rs = bumpSlots rt Zero slots rs

-- | 'bumpCon' on a list of constructors.
bumpCons :: RoleTable -> List Con -> List Role -> List Role
bumpCons _ [] rs = rs
bumpCons rt (c : cs) rs = bumpCons rt cs (bumpCon rt c rs)

-- | One demand pass for one declaration (in source parameter order).
stepDecl :: RoleTable -> Decl -> List Role -> List Role
stepDecl _ (MkFamilyDecl ks _ _) _ = nominalParams ks
stepDecl _ (MkIdxFamilyDecl ks _ _ _) _ = nominalParams ks
stepDecl rt (MkDecl ks cs) rs = revRoles (bumpCons rt cs (bumpKinds rt ks rs []))
stepDecl rt (MkCoDecl ks cs) rs = revRoles (bumpCons rt cs (bumpKinds rt ks rs []))
stepDecl rt (MkNewDecl ks rep) rs = revRoles (bumpTy rt Zero rep RRep (bumpKinds rt ks rs []))

-- | One demand pass over a list of declarations.
stepDecls :: RoleTable -> List Decl -> RoleTable -> RoleTable
stepDecls _ [] _ = []
stepDecls _ (_ : _) [] = []
stepDecls rt (decl : ds) (rs : rts) = stepDecl rt decl rs : stepDecls rt ds rts

-- | A role list has the same length as a parameter kind list.
type RoleLen :: List Kind -> List Role -> Type
data RoleLen ks rs where
    RLNil :: RoleLen [] []
    RLCons :: RoleLen ks rs -> RoleLen (k : ks) (r : rs)

-- | Family role vectors contain one nominal entry per kind.
nominalLen :: foreach (ks :: List Kind) -> RoleLen ks (nominalParams ks)
nominalLen [] = RLNil
nominalLen (_ : ks) = RLCons (nominalLen ks)

-- | Nominal roles bound every other role above.
belowNominal :: foreach (ks :: List Kind) (rs :: List Role) -> RoleLen ks rs -> RolesLe rs (nominalParams ks)
belowNominal [] [] RLNil = ListLENil
belowNominal (_ : ks) (_ : rs) (RLCons l) = ListLECons (MkRoleLe RGNom) (belowNominal ks rs l)

-- | A family role vector cannot be strengthened.
aboveNominal :: foreach (ks :: List Kind) (rs :: List Role) -> RolesLe (nominalParams ks) rs -> rs :~: nominalParams ks
aboveNominal [] [] ListLENil = Refl
aboveNominal (_ : ks) (_ : rs) (ListLECons (MkRoleLe RGNom) l) = case aboveNominal ks rs l of Refl -> Refl

-- | Extract 'RoleLen' from 'RoleKinds'.
roleKindsLen :: RoleKinds rt rs ks rsRev -> RoleLen ks rs
roleKindsLen RKNil = RLNil
roleKindsLen (RKCons _ rest) = RLCons (roleKindsLen rest)

-- | Drop equal-length reversed prefixes from 'RolesLe' on 'revAppendRoles'.
revAppendRolesSuffixLe ::
    forall ks.
    foreach (rs1 :: List Role) (rs2 :: List Role) (acc1 :: List Role) (acc2 :: List Role) ->
    RoleLen ks rs1 ->
    RoleLen ks rs2 ->
    RolesLe (revAppendRoles rs1 acc1) (revAppendRoles rs2 acc2) ->
    RolesLe acc1 acc2
revAppendRolesSuffixLe [] [] _ _ RLNil RLNil le = le
revAppendRolesSuffixLe [] (_ : _) _ _ RLNil l _ = case l of {}
revAppendRolesSuffixLe (_ : _) [] _ _ (RLCons _) l _ = case l of {}
revAppendRolesSuffixLe (r1 : rs1) (r2 : rs2) acc1 acc2 (RLCons rl1) (RLCons rl2) le =
    case revAppendRolesSuffixLe rs1 rs2 (r1 : acc1) (r2 : acc2) rl1 rl2 le of
        ListLECons _ rest -> rest

-- | Shape witness: a role table matches the parameter counts of declarations.
type ShapeDecls :: List Decl -> RoleTable -> Type
data ShapeDecls ds rt where
    SDNil :: ShapeDecls [] []
    SDDecl :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkDecl ks cs : ds) (rs : rts)
    SDCoDecl :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkCoDecl ks cs : ds) (rs : rts)
    SDFamily :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkFamilyDecl ks mode rules : ds) (rs : rts)
    SDIdxFamily :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkIdxFamilyDecl ks res mode rules : ds) (rs : rts)
    SDNew :: RoleLen ks rs -> ShapeDecls ds rts -> ShapeDecls (MkNewDecl ks rep : ds) (rs : rts)

-- | A role list lookup together with its length match.
type ShapeLookup :: RoleTable -> Nat -> List Kind -> Type
data ShapeLookup rt d ks where
    ShapeLookup :: Lookup rt d drs -> RoleLen ks drs -> ShapeLookup rt d ks

-- | 'ShapeDecls' lookup for an algebraic datatype.
shapeLookupDecl ::
    ShapeDecls ds rt ->
    Lookup ds d (MkDecl ks cs) ->
    ShapeLookup rt d ks
shapeLookupDecl sd LHere = case sd of
    SDDecl rl _ -> ShapeLookup LHere rl
shapeLookupDecl sd (LThere l) = case sd of
    SDDecl _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDCoDecl _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDFamily _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDIdxFamily _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDNew _ rest -> case shapeLookupDecl rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'ShapeDecls' lookup for a newtype.
shapeLookupNew ::
    ShapeDecls ds rt ->
    Lookup ds d (MkNewDecl ks rep) ->
    ShapeLookup rt d ks
shapeLookupNew sd LHere = case sd of
    SDNew rl _ -> ShapeLookup LHere rl
shapeLookupNew sd (LThere l) = case sd of
    SDDecl _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDCoDecl _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDFamily _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDIdxFamily _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDNew _ rest -> case shapeLookupNew rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'ShapeDecls' lookup for any declaration (datatype or newtype).
shapeLookupAny ::
    ShapeDecls ds rt ->
    Lookup ds d decl ->
    ShapeLookup rt d (declParams decl)
shapeLookupAny sd LHere = case sd of
    SDDecl rl _ -> ShapeLookup LHere rl
    SDCoDecl rl _ -> ShapeLookup LHere rl
    SDFamily rl _ -> ShapeLookup LHere rl
    SDIdxFamily rl _ -> ShapeLookup LHere rl
    SDNew rl _ -> ShapeLookup LHere rl
shapeLookupAny sd (LThere l) = case sd of
    SDDecl _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDCoDecl _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDFamily _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDIdxFamily _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl
    SDNew _ rest -> case shapeLookupAny rest l of
        ShapeLookup l' rl -> ShapeLookup (LThere l') rl

-- | 'RolesLe' keeps 'RoleLen'.
roleLenLe :: RoleLen ks rs1 -> RolesLe rs1 rs2 -> RoleLen ks rs2
roleLenLe RLNil ListLENil = RLNil
roleLenLe (RLCons rl) (ListLECons _ le) = RLCons (roleLenLe rl le)

-- | 'RoleTableLe' keeps 'ShapeDecls'.
shapeLe :: ShapeDecls ds rt1 -> RoleTableLe rt1 rt2 -> ShapeDecls ds rt2
shapeLe SDNil ListLENil = SDNil
shapeLe (SDDecl rl rest) (ListLECons le rtle) = SDDecl (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDCoDecl rl rest) (ListLECons le rtle) = SDCoDecl (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDFamily rl rest) (ListLECons le rtle) = SDFamily (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDIdxFamily rl rest) (ListLECons le rtle) = SDIdxFamily (roleLenLe rl le) (shapeLe rest rtle)
shapeLe (SDNew rl rest) (ListLECons le rtle) = SDNew (roleLenLe rl le) (shapeLe rest rtle)

-- | 'initParams' matches parameter kinds.
initParamsLen :: foreach (ks :: List Kind) -> RoleLen ks (initParams ks)
initParamsLen [] = RLNil
initParamsLen (_ : ks) = RLCons (initParamsLen ks)

-- | 'initRoles' has the shape of @sig@.
initRolesShape :: foreach (sig :: Sig) -> ShapeDecls sig (initRoles sig)
initRolesShape [] = SDNil
initRolesShape (MkDecl ks _ : ds) = SDDecl (initParamsLen ks) (initRolesShape ds)
initRolesShape (MkCoDecl ks _ : ds) = SDCoDecl (initParamsLen ks) (initRolesShape ds)
initRolesShape (MkFamilyDecl ks _ _ : ds) = SDFamily (nominalLen ks) (initRolesShape ds)
initRolesShape (MkIdxFamilyDecl ks _ _ _ : ds) = SDIdxFamily (nominalLen ks) (initRolesShape ds)
initRolesShape (MkNewDecl ks _ : ds) = SDNew (initParamsLen ks) (initRolesShape ds)

-- | 'initParams' is at most any role list of the same length.
initParamsLe :: foreach (ks :: List Kind) -> RoleLen ks rs -> RolesLe (initParams ks) rs
initParamsLe [] RLNil = ListLENil
initParamsLe (_ : ks) (RLCons rl) = ListLECons (MkRoleLe RGPhant) (initParamsLe ks rl)

-- | 'initRoles' is at most any sound role table.
initRolesLe :: foreach (ds :: List Decl) -> RolesOk sig rt ds rts -> RoleTableLe (initRoles ds) rts
initRolesLe [] RolesNil = ListLENil
initRolesLe (MkDecl ks _ : ds) (RolesDecl rk _ rest) = ListLECons (initParamsLe ks (roleKindsLen rk)) (initRolesLe ds rest)
initRolesLe (MkCoDecl ks _ : ds) (RolesCoDecl rk _ rest) = ListLECons (initParamsLe ks (roleKindsLen rk)) (initRolesLe ds rest)
initRolesLe (MkFamilyDecl ks _ _ : ds) (RolesFamily rest) = ListLECons (rolesLeRefl (nominalParams ks)) (initRolesLe ds rest)
initRolesLe (MkIdxFamilyDecl ks _ _ _ : ds) (RolesIdxFamily rest) = ListLECons (rolesLeRefl (nominalParams ks)) (initRolesLe ds rest)
initRolesLe (MkNewDecl ks _ : ds) (RolesNew rk _ rest) = ListLECons (initParamsLe ks (roleKindsLen rk)) (initRolesLe ds rest)

-- | Monotonicity of 'bumpAt'.
bumpAtMono :: foreach (p :: Nat) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpAt p req rs)
bumpAtMono _ _ [] = ListLENil
bumpAtMono Zero req (r : rs) = ListLECons (MkRoleLe (maxRoleGeL r req)) (rolesLeRefl rs)
bumpAtMono (Succ p) req (r : rs) = ListLECons (MkRoleLe (roleGeRefl r)) (bumpAtMono p req rs)

-- | Monotonicity of 'bumpVar'.
bumpVarMono :: foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpVar d x req rs)
bumpVarMono Zero p req rs = bumpAtMono p req rs
bumpVarMono (Succ _) Zero _ rs = rolesLeRefl rs
bumpVarMono (Succ d) (Succ x) req rs = bumpVarMono d x req rs

-- | Monotonicity of 'bumpTy'.
bumpTyMono :: foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpTy rt d t req rs)
bumpTyMono _ _ _ RPhant rs = rolesLeRefl rs
bumpTyMono rt d t RRep rs = bumpTyActMono rt d t RRep rs
bumpTyMono rt d t RNom rs = bumpTyActMono rt d t RNom rs

-- | Monotonicity of 'bumpKind'.
bumpKindMono :: foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) -> RolesLe rs (bumpKind rt d k rs)
bumpKindMono rt d (KTy KClassSort h) rs = bumpTyMono rt d h RNom rs
bumpKindMono rt d (KTy (KClassVal h) a) rs = rolesLeTrans (bumpTyMono rt d h RNom rs) (bumpTyMono rt d a RNom (bumpTy rt d h RNom rs))
bumpKindMono rt d (KFun m k1 k2) rs =
    rolesLeTrans (rolesLeTrans (bumpKindMono rt d k1 rs) (bumpKindMono rt (Succ d) k2 (bumpKind rt d k1 rs))) (bumpTyMono rt d m RNom (bumpKind rt (Succ d) k2 (bumpKind rt d k1 rs)))
bumpKindMono rt d (KCoFun t1 t2 k) rs =
    rolesLeTrans
        (bumpTyMono rt d t1 RNom rs)
        ( rolesLeTrans
            (bumpTyMono rt d t2 RNom (bumpTy rt d t1 RNom rs))
            (bumpKindMono rt (Succ d) k (bumpTy rt d t2 RNom (bumpTy rt d t1 RNom rs)))
        )

-- | Monotonicity of one spine step.
bumpAppMonoStep ::
    foreach (rt :: RoleTable) (d :: Nat) (a :: Ty) (req :: Role) (rs :: List Role) (res :: BumpSpineRes) ->
    RolesLe rs (bumpSpineRoles res) ->
    RolesLe rs (bumpSpineRoles (bumpAppStep rt d a req res))
bumpAppMonoStep rt d a req _ (MkBumpSpine (Just (r : _)) rs1) le =
    rolesLeTrans le (bumpTyMono rt d a (composeRole req r) rs1)
bumpAppMonoStep rt d a req _ (MkBumpSpine (Just []) rs1) le =
    rolesLeTrans le (bumpTyMono rt d a (composeRole req RNom) rs1)
bumpAppMonoStep rt d a req _ (MkBumpSpine Nothing rs1) le =
    rolesLeTrans le (bumpTyMono rt d a (composeRole req RNom) rs1)

-- | Monotonicity of 'bumpTyAct'.
bumpTyActMono :: foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) -> RolesLe rs (bumpTyAct rt d t req rs)
bumpTyActMono _ d (TVar x) req rs = bumpVarMono d x req rs
bumpTyActMono _ _ TSort _ rs = rolesLeRefl rs
bumpTyActMono rt d (TTypeHead _ r) _ rs = bumpTyMono rt d r RNom rs
bumpTyActMono _ _ TLevity _ rs = rolesLeRefl rs
bumpTyActMono _ _ (TLevVal _) _ rs = rolesLeRefl rs
bumpTyActMono _ _ TRuntimeRep _ rs = rolesLeRefl rs
bumpTyActMono rt d (TRepBoxed l) _ rs = bumpTyMono rt d l RNom rs
bumpTyActMono _ _ (TRepScalar _) _ rs = rolesLeRefl rs
bumpTyActMono rt d (TRepTuple reps) _ rs = bumpTysMono rt d reps RNom rs
bumpTyActMono rt d (TRepSum reps) _ rs = bumpTysMono rt d reps RNom rs
bumpTyActMono rt d (TStatePrim s) _ rs = bumpTyMono rt d s RNom rs
bumpTyActMono rt d (TUnboxedTuple reps ts) req rs =
    rolesLeTrans (bumpTysMono rt d reps RNom rs) (bumpTysMono rt d ts req (bumpTys rt d reps RNom rs))
bumpTyActMono rt d (TUnboxedSum reps ts) req rs =
    rolesLeTrans (bumpTysMono rt d reps RNom rs) (bumpTysMono rt d ts req (bumpTys rt d reps RNom rs))
bumpTyActMono rt d (TArr _ m mp h1 h2 a b) req rs =
    let rs1 = bumpTy rt d a req rs
        rs2 = bumpTy rt d b req rs1
        rs3 = bumpTy rt d m RNom rs2
        rs4 = bumpTy rt d mp RNom rs3
        rs5 = bumpTy rt d h1 RNom rs4
     in rolesLeTrans
            (bumpTyMono rt d a req rs)
            ( rolesLeTrans
                (bumpTyMono rt d b req rs1)
                ( rolesLeTrans
                    (bumpTyMono rt d m RNom rs2)
                    (rolesLeTrans (bumpTyMono rt d mp RNom rs3) (rolesLeTrans (bumpTyMono rt d h1 RNom rs4) (bumpTyMono rt d h2 RNom rs5)))
                )
            )
bumpTyActMono rt d (TAll _ m k b) req rs =
    rolesLeTrans (rolesLeTrans (bumpKindMono rt d k rs) (bumpTyMono rt (Succ d) b req (bumpKind rt d k rs))) (bumpTyMono rt d m RNom (bumpTy rt (Succ d) b req (bumpKind rt d k rs)))
bumpTyActMono rt d (TExists _ k b) req rs =
    rolesLeTrans (bumpKindMono rt d k rs) (bumpTyMono rt (Succ d) b req (bumpKind rt d k rs))
bumpTyActMono rt d (TPi _ _ mp a b) req rs =
    let rs1 = bumpTy rt d a RNom rs
        rs2 = bumpTy rt (Succ d) b req rs1
     in rolesLeTrans (bumpTyMono rt d a RNom rs) (rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) (bumpTyMono rt d mp RNom rs2))
bumpTyActMono rt d (TCoArr k1 k2 t1 t2 b) req rs =
    let rs1 = bumpKind rt d k1 rs
        rs2 = bumpKind rt d k2 rs1
        rs3 = bumpTy rt d t1 RNom rs2
        rs4 = bumpTy rt d t2 RNom rs3
     in rolesLeTrans
            (bumpKindMono rt d k1 rs)
            ( rolesLeTrans
                (bumpKindMono rt d k2 rs1)
                ( rolesLeTrans
                    (bumpTyMono rt d t1 RNom rs2)
                    (rolesLeTrans (bumpTyMono rt d t2 RNom rs3) (bumpTyMono rt (Succ d) b req rs4))
                )
            )
bumpTyActMono rt d (TCoArrR t1 t2 b) req rs =
    rolesLeTrans
        (bumpTyMono rt d t1 req rs)
        ( rolesLeTrans
            (bumpTyMono rt d t2 req (bumpTy rt d t1 req rs))
            (bumpTyMono rt (Succ d) b req (bumpTy rt d t2 req (bumpTy rt d t1 req rs)))
        )
bumpTyActMono _ _ TMatchability _ rs = rolesLeRefl rs
bumpTyActMono _ _ TMultiplicity _ rs = rolesLeRefl rs
bumpTyActMono _ _ TMultOne _ rs = rolesLeRefl rs
bumpTyActMono _ _ TMultMany _ rs = rolesLeRefl rs
bumpTyActMono rt d (TMultMul p q) _ rs =
    rolesLeTrans (bumpTyMono rt d p RNom rs) (bumpTyMono rt d q RNom (bumpTy rt d p RNom rs))
bumpTyActMono _ _ TSize _ rs = rolesLeRefl rs
bumpTyActMono _ _ TExtSize _ rs = rolesLeRefl rs
bumpTyActMono _ _ TSize0 _ rs = rolesLeRefl rs
bumpTyActMono rt d (TSizeUp i) _ rs = bumpTyMono rt d i RNom rs
bumpTyActMono rt d (TSizeMax i j) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d j RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeFin i) _ rs = bumpTyMono rt d i RNom rs
bumpTyActMono _ _ TSizeInfty _ rs = rolesLeRefl rs
bumpTyActMono rt d (TSizeLt _ i j) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d j RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeLe _ i j) _ rs =
    rolesLeTrans (bumpTyMono rt d i RNom rs) (bumpTyMono rt d j RNom (bumpTy rt d i RNom rs))
bumpTyActMono rt d (TSizeSub a b) _ rs =
    rolesLeTrans (bumpTyMono rt d a RNom rs) (bumpTyMono rt d b RNom (bumpTy rt d a RNom rs))
bumpTyActMono rt d (TDelayed _ mf i f) _ rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d i RNom rs1
     in rolesLeTrans (bumpTyMono rt d mf RNom rs) (rolesLeTrans (bumpTyMono rt d i RNom rs1) (bumpTyMono rt d f RNom rs2))
bumpTyActMono rt d (TSizeArr p b) req rs =
    rolesLeTrans (bumpTyMono rt d p RNom rs) (bumpTyMono rt d b req (bumpTy rt d p RNom rs))
bumpTyActMono rt d (TCApp f _) req rs = bumpTyMono rt d f req rs
bumpTyActMono rt d (TSolo a) req rs = bumpTyMono rt d a req rs
bumpTyActMono _ _ (TPrim _) _ rs = rolesLeRefl rs
bumpTyActMono _ _ (TCon _) _ rs = rolesLeRefl rs
bumpTyActMono rt d (TApp f a) req rs =
    bumpAppMonoStep rt d a req rs (bumpApp rt d f req rs) (bumpTyActMono rt d f req rs)
bumpTyActMono rt d (TCast t _) req rs = bumpTyMono rt d t req rs
bumpTyActMono rt d (TFam _ args) _ rs = bumpTysMono rt d args RNom rs
bumpTyActMono rt d (TPro _ _ ts fs) _ rs =
    rolesLeTrans (bumpTysMono rt d ts RNom rs) (bumpTysMono rt d fs RNom (bumpTys rt d ts RNom rs))
bumpTyActMono rt d (THidden e) _ rs = bumpExprMono rt d e rs
bumpTyActMono rt d (TTm e) _ rs = bumpExprMono rt d e rs

-- | Monotonicity of 'bumpTys'.
bumpTysMono ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    RolesLe rs (bumpTys rt d us req rs)
bumpTysMono _ _ [] _ rs = rolesLeRefl rs
bumpTysMono rt d (u : us) req rs =
    rolesLeTrans
        (bumpTyMono rt d u req rs)
        (bumpTysMono rt d us req (bumpTy rt d u req rs))

-- | Monotonicity of 'bumpSubMult'.
bumpSubMultMono ::
    foreach (rt :: RoleTable) (d :: Nat) (sc :: SubMultCo) (rs :: List Role) ->
    RolesLe rs (bumpSubMult rt d sc rs)
bumpSubMultMono _ _ (SMCoRefl _) rs = rolesLeRefl rs
bumpSubMultMono rt d (SMCoOne _ mf w ha hb a b) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d w RNom rs1
        rs3 = bumpTy rt d ha RNom rs2
        rs4 = bumpTy rt d hb RNom rs3
        rs5 = bumpTy rt d a RNom rs4
     in rolesLeTrans (bumpTyMono rt d mf RNom rs) (rolesLeTrans (bumpTyMono rt d w RNom rs1) (rolesLeTrans (bumpTyMono rt d ha RNom rs2) (rolesLeTrans (bumpTyMono rt d hb RNom rs3) (rolesLeTrans (bumpTyMono rt d a RNom rs4) (bumpTyMono rt d b RNom rs5)))))
bumpSubMultMono rt d (SMCoArr _ mf mp ha hb c1 c2) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d mp RNom rs1
        rs3 = bumpTy rt d ha RNom rs2
        rs4 = bumpTy rt d hb RNom rs3
        rs5 = bumpSubMult rt d c1 rs4
     in rolesLeTrans (bumpTyMono rt d mf RNom rs) (rolesLeTrans (bumpTyMono rt d mp RNom rs1) (rolesLeTrans (bumpTyMono rt d ha RNom rs2) (rolesLeTrans (bumpTyMono rt d hb RNom rs3) (rolesLeTrans (bumpSubMultMono rt d c1 rs4) (bumpSubMultMono rt d c2 rs5)))))
bumpSubMultMono rt d (SMCoAll _ mf k c) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpKind rt d k rs1
     in rolesLeTrans (bumpTyMono rt d mf RNom rs) (rolesLeTrans (bumpKindMono rt d k rs1) (bumpSubMultMono rt (Succ d) c rs2))
bumpSubMultMono rt d (SMCoPi _ _ mp a c) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d a RNom rs1
     in rolesLeTrans (bumpTyMono rt d mp RNom rs) (rolesLeTrans (bumpTyMono rt d a RNom rs1) (bumpSubMultMono rt (Succ d) c rs2))
bumpSubMultMono rt d (SMCoTrans c1 c2) rs =
    rolesLeTrans (bumpSubMultMono rt d c1 rs) (bumpSubMultMono rt d c2 (bumpSubMult rt d c1 rs))

-- | Monotonicity of 'bumpSizeSub'.
bumpSizeSubMono ::
    foreach (rt :: RoleTable) (d :: Nat) (sc :: SizeSubEv) (rs :: List Role) ->
    RolesLe rs (bumpSizeSub rt d sc rs)
bumpSizeSubMono _ d (SSubVar x) rs = bumpVarMono d x RNom rs
bumpSizeSubMono rt d (SubCast c _) rs = bumpSizeSubMono rt d c rs
bumpSizeSubMono rt d (SubRefl a) rs = bumpTyMono rt d a RNom rs
bumpSizeSubMono rt d (SubTrans s1 s2) rs =
    rolesLeTrans (bumpSizeSubMono rt d s1 rs) (bumpSizeSubMono rt d s2 (bumpSizeSub rt d s1 rs))
bumpSizeSubMono rt d (SubFun _ mf mp s1 s2) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d mp RNom rs1
        rs3 = bumpSizeSub rt d s1 rs2
     in rolesLeTrans
            (bumpTyMono rt d mf RNom rs)
            (rolesLeTrans (bumpTyMono rt d mp RNom rs1) (rolesLeTrans (bumpSizeSubMono rt d s1 rs2) (bumpSizeSubMono rt d s2 rs3)))
bumpSizeSubMono rt d (SubDelay _ i k f h _ pw) rs =
    let rs1 = bumpTy rt d i RNom rs
        rs2 = bumpTy rt d k RNom rs1
        rs3 = bumpTy rt d f RNom rs2
        rs4 = bumpTy rt d h RNom rs3
     in rolesLeTrans
            (bumpTyMono rt d i RNom rs)
            ( rolesLeTrans
                (bumpTyMono rt d k RNom rs1)
                ( rolesLeTrans
                    (bumpTyMono rt d f RNom rs2)
                    (rolesLeTrans (bumpTyMono rt d h RNom rs3) (bumpSizeSubMono rt (Succ (Succ d)) pw rs4))
                )
            )
bumpSizeSubMono rt d (SubCov _ _ pre post i j _) rs =
    let rs1 = bumpTys rt d pre RNom rs
        rs2 = bumpTys rt d post RNom rs1
        rs3 = bumpTy rt d i RNom rs2
     in rolesLeTrans
            (bumpTysMono rt d pre RNom rs)
            (rolesLeTrans (bumpTysMono rt d post RNom rs1) (rolesLeTrans (bumpTyMono rt d i RNom rs2) (bumpTyMono rt d j RNom rs3)))
bumpSizeSubMono rt d (SubContra _ _ pre post i j _) rs =
    let rs1 = bumpTys rt d pre RNom rs
        rs2 = bumpTys rt d post RNom rs1
        rs3 = bumpTy rt d i RNom rs2
     in rolesLeTrans
            (bumpTysMono rt d pre RNom rs)
            (rolesLeTrans (bumpTysMono rt d post RNom rs1) (rolesLeTrans (bumpTyMono rt d i RNom rs2) (bumpTyMono rt d j RNom rs3)))

-- | Monotonicity of 'bumpCloseCo'.
bumpCloseCoMono ::
    foreach (rt :: RoleTable) (d :: Nat) (tgt :: CloseCoTarget) (rs :: List Role) ->
    RolesLe rs (bumpCloseCo rt d tgt rs)
bumpCloseCoMono rt d (CCTCon _ pre post _) rs =
    rolesLeTrans (bumpTysMono rt d pre RNom rs) (bumpTysMono rt d post RNom (bumpTys rt d pre RNom rs))
bumpCloseCoMono rt d (CCTDelay mf fn) rs =
    rolesLeTrans (bumpTyMono rt d mf RNom rs) (bumpTyMono rt d fn RNom (bumpTy rt d mf RNom rs))
bumpCloseCoMono rt d (CCTArr _ mf mp a tgt) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d mp RNom rs1
        rs3 = bumpTy rt d a RNom rs2
     in rolesLeTrans
            (bumpTyMono rt d mf RNom rs)
            (rolesLeTrans (bumpTyMono rt d mp RNom rs1) (rolesLeTrans (bumpTyMono rt d a RNom rs2) (bumpCloseCoMono rt d tgt rs3)))

-- | Monotonicity of 'bumpRArgs'.
bumpRArgsMono ::
    foreach (rt :: RoleTable) (d :: Nat) (rargs :: List RArg) (rs :: List Role) ->
    RolesLe rs (bumpRArgs rt d rargs rs)
bumpRArgsMono _ _ [] rs = rolesLeRefl rs
bumpRArgsMono rt d (RANom _ : rest) rs = bumpRArgsMono rt d rest rs
bumpRArgsMono rt d (RARep r : rest) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpRArgsMono rt d rest (bumpRCo rt d r rs))
bumpRArgsMono rt d (RAPhant t1 t2 : rest) rs =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
     in rolesLeTrans (bumpTyMono rt d t1 RNom rs) (rolesLeTrans (bumpTyMono rt d t2 RNom rs1) (bumpRArgsMono rt d rest rs2))
bumpRArgsMono rt d (RASizeOrd _ : rest) rs = bumpRArgsMono rt d rest rs
bumpRArgsMono rt d (RASizeSub sc : rest) rs =
    rolesLeTrans (bumpSizeSubMono rt d sc rs) (bumpRArgsMono rt d rest (bumpSizeSub rt d sc rs))

-- | Monotonicity of 'bumpRCo'.
bumpRCoMono ::
    foreach (rt :: RoleTable) (d :: Nat) (rco :: RCo) (rs :: List Role) ->
    RolesLe rs (bumpRCo rt d rco rs)
bumpRCoMono rt d (RCoRefl t) rs = bumpTyMono rt d t RNom rs
bumpRCoMono _ d (RCoVar x) rs = bumpVarMono d x RNom rs
bumpRCoMono rt d (RCoRCoArrR r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoRCoArrL r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoSym r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoTrans r1 r2) rs =
    rolesLeTrans (bumpRCoMono rt d r1 rs) (bumpRCoMono rt d r2 (bumpRCo rt d r1 rs))
bumpRCoMono _ _ (RCoSub _) rs = rolesLeRefl rs
bumpRCoMono rt d (RCoNew _ ts) rs = bumpTysMono rt d ts RNom rs
bumpRCoMono rt d (RCoArr _ mf _ r1 r2) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpRCo rt d r1 rs1
     in rolesLeTrans (bumpTyMono rt d mf RNom rs) (rolesLeTrans (bumpRCoMono rt d r1 rs1) (bumpRCoMono rt d r2 rs2))
bumpRCoMono rt d (RCoAll _ mf k r) rs =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpKind rt d k rs1
     in rolesLeTrans (bumpTyMono rt d mf RNom rs) (rolesLeTrans (bumpKindMono rt d k rs1) (bumpRCoMono rt (Succ d) r rs2))
bumpRCoMono rt d (RCoAllD _ _ _ rb) rs = bumpRCoMono rt (Succ d) rb rs
bumpRCoMono rt d (RCoExists _ r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoReplay _ _ orig cur) rs =
    rolesLeTrans (bumpExprMono rt d orig rs) (bumpExprMono rt d cur (bumpExpr rt d orig rs))
bumpRCoMono rt d (RCoPackPush _ _ pkg co) rs =
    rolesLeTrans (bumpExprMono rt d pkg rs) (bumpRCoMono rt d co (bumpExpr rt d pkg rs))
bumpRCoMono rt d (RCoPi _ _ _ mp a r) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d a RNom rs1
     in rolesLeTrans (bumpTyMono rt d mp RNom rs) (rolesLeTrans (bumpTyMono rt d a RNom rs1) (bumpRCoMono rt (Succ d) r rs2))
bumpRCoMono rt d (RCoPiD _ _ _ _ _ c2) rs = bumpRCoMono rt (Succ d) c2 rs
bumpRCoMono rt d (RCoCon _ rargs) rs = bumpRArgsMono rt d rargs rs
bumpRCoMono rt d (RCoApp r _) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoFunDom r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoFunInst r e) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpExprMono rt d e (bumpRCo rt d r rs))
bumpRCoMono rt d (RCoDom r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoCod r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoSoloField r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoInst r t) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpTyMono rt d t RNom (bumpRCo rt d r rs))
bumpRCoMono rt d (RCoInstK r t) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpTyMono rt d t RNom (bumpRCo rt d r rs))
bumpRCoMono rt d (RCoInstArr r t) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpTyMono rt d t RNom (bumpRCo rt d r rs))
bumpRCoMono rt d (RCoPiDom r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoInstR r e) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpExprMono rt d e (bumpRCo rt d r rs))
bumpRCoMono rt d (RCoCoInst r _) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoRCoInst r1 r2) rs =
    rolesLeTrans (bumpRCoMono rt d r1 rs) (bumpRCoMono rt d r2 (bumpRCo rt d r1 rs))
bumpRCoMono rt d (RCoField _ _ xs kos es r) rs =
    let rs1 = bumpTys rt d xs RNom rs
        rs2 = bumpRArgs rt d kos rs1
        rs3 = bumpExprs rt d es rs2
     in rolesLeTrans
            (bumpTysMono rt d xs RNom rs)
            (rolesLeTrans (bumpRArgsMono rt d kos rs1) (rolesLeTrans (bumpExprsMono rt d es rs2) (bumpRCoMono rt d r rs3)))
bumpRCoMono rt d (RCoSizeArr _ r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoSizeArrCod r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoUTuple reps rcos) rs =
    rolesLeTrans (bumpTysMono rt d reps RNom rs) (bumpRCosMono rt d rcos (bumpTys rt d reps RNom rs))
bumpRCoMono rt d (RCoUTupleElem _ r) rs = bumpRCoMono rt d r rs
bumpRCoMono rt d (RCoUSum reps rcos) rs =
    rolesLeTrans (bumpTysMono rt d reps RNom rs) (bumpRCosMono rt d rcos (bumpTys rt d reps RNom rs))
bumpRCoMono rt d (RCoUSumElem _ r) rs = bumpRCoMono rt d r rs

-- | Monotonicity of 'bumpRCos'.
bumpRCosMono ::
    foreach (rt :: RoleTable) (d :: Nat) (rcos :: List RCo) (rs :: List Role) ->
    RolesLe rs (bumpRCos rt d rcos rs)
bumpRCosMono _ _ [] rs = rolesLeRefl rs
bumpRCosMono rt d (r : rcos) rs =
    rolesLeTrans (bumpRCoMono rt d r rs) (bumpRCosMono rt d rcos (bumpRCo rt d r rs))

-- | Monotonicity of 'bumpExpr'.
bumpExprMono ::
    foreach (rt :: RoleTable) (d :: Nat) (e :: Expr) (rs :: List Role) ->
    RolesLe rs (bumpExpr rt d e rs)
bumpExprMono _ _ (EMatch _) rs = rolesLeRefl rs
bumpExprMono _ _ EMultOne rs = rolesLeRefl rs
bumpExprMono _ _ EMultMany rs = rolesLeRefl rs
bumpExprMono rt d (EMultMul p q) rs =
    rolesLeTrans (bumpExprMono rt d p rs) (bumpExprMono rt d q (bumpExpr rt d p rs))
bumpExprMono _ _ ESize0 rs = rolesLeRefl rs
bumpExprMono rt d (ESizeUp i) rs = bumpExprMono rt d i rs
bumpExprMono rt d (ESizeMax i j) rs =
    rolesLeTrans (bumpExprMono rt d i rs) (bumpExprMono rt d j (bumpExpr rt d i rs))
bumpExprMono rt d (ESizeFin i) rs = bumpExprMono rt d i rs
bumpExprMono _ _ ESizeInfty rs = rolesLeRefl rs
bumpExprMono _ d (EVar x) rs = bumpVarMono d x RNom rs
bumpExprMono rt d (ELam _ mp a b) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d a RNom rs1
     in rolesLeTrans (bumpTyMono rt d mp RNom rs) (rolesLeTrans (bumpTyMono rt d a RNom rs1) (bumpExprMono rt (Succ d) b rs2))
bumpExprMono rt d (ELamR _ _ mp a b) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d a RNom rs1
     in rolesLeTrans (bumpTyMono rt d mp RNom rs) (rolesLeTrans (bumpTyMono rt d a RNom rs1) (bumpExprMono rt (Succ d) b rs2))
bumpExprMono rt d (ESolo e) rs = bumpExprMono rt d e rs
bumpExprMono rt d (ECaseSolo e arm) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpExprMono rt d arm (bumpExpr rt d e rs))
bumpExprMono rt d (EIntAdd _ f a) rs =
    rolesLeTrans (bumpExprMono rt d f rs) (bumpExprMono rt d a (bumpExpr rt d f rs))
bumpExprMono rt d (EPrimOp1 _ _ a) rs = bumpExprMono rt d a rs
bumpExprMono rt d (EPrimOp2 _ _ a b) rs =
    rolesLeTrans (bumpExprMono rt d a rs) (bumpExprMono rt d b (bumpExpr rt d a rs))
bumpExprMono rt d (EUTuple reps ts es) rs =
    let rs1 = bumpTys rt d reps RNom rs
        rs2 = bumpTys rt d ts RNom rs1
     in rolesLeTrans (bumpTysMono rt d reps RNom rs) (rolesLeTrans (bumpTysMono rt d ts RNom rs1) (bumpExprsMono rt d es rs2))
bumpExprMono rt d (ECaseUTuple e r arm) rs =
    let rs1 = bumpExpr rt d e rs
        rs2 = bumpTy rt d r RNom rs1
     in rolesLeTrans (bumpExprMono rt d e rs) (rolesLeTrans (bumpTyMono rt d r RNom rs1) (bumpExprMono rt d arm rs2))
bumpExprMono rt d (EUSum reps ts _ e) rs =
    let rs1 = bumpTys rt d reps RNom rs
        rs2 = bumpTys rt d ts RNom rs1
     in rolesLeTrans (bumpTysMono rt d reps RNom rs) (rolesLeTrans (bumpTysMono rt d ts RNom rs1) (bumpExprMono rt d e rs2))
bumpExprMono rt d (ECaseUSum e r arms) rs =
    let rs1 = bumpExpr rt d e rs
        rs2 = bumpTy rt d r RNom rs1
     in rolesLeTrans (bumpExprMono rt d e rs) (rolesLeTrans (bumpTyMono rt d r RNom rs1) (bumpExprsMono rt d arms rs2))
bumpExprMono rt d (EApp f a) rs =
    rolesLeTrans (bumpExprMono rt d f rs) (bumpExprMono rt d a (bumpExpr rt d f rs))
bumpExprMono rt d (ETLam _ k b) rs =
    rolesLeTrans (bumpKindMono rt d k rs) (bumpExprMono rt (Succ d) b (bumpKind rt d k rs))
bumpExprMono rt d (ETApp e t) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpTyMono rt d t RNom (bumpExpr rt d e rs))
bumpExprMono rt d (ECoLam t1 t2 b) rs =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
     in rolesLeTrans (bumpTyMono rt d t1 RNom rs) (rolesLeTrans (bumpTyMono rt d t2 RNom rs1) (bumpExprMono rt (Succ d) b rs2))
bumpExprMono rt d (ECoLamR t1 t2 b) rs =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
     in rolesLeTrans (bumpTyMono rt d t1 RNom rs) (rolesLeTrans (bumpTyMono rt d t2 RNom rs1) (bumpExprMono rt (Succ d) b rs2))
bumpExprMono rt d (ECoApp f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (ECoAppR f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (ECast e _) rs = bumpExprMono rt d e rs
bumpExprMono rt d (ECastR e rco) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpRCoMono rt d rco (bumpExpr rt d e rs))
bumpExprMono rt d (ESubMult e sc) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpSubMultMono rt d sc (bumpExpr rt d e rs))
bumpExprMono rt d (EPack sc w e) rs =
    let rs1 = bumpTy rt d sc RNom rs
        rs2 = bumpTy rt d w RNom rs1
     in rolesLeTrans (bumpTyMono rt d sc RNom rs) (rolesLeTrans (bumpTyMono rt d w RNom rs1) (bumpExprMono rt d e rs2))
bumpExprMono rt d (EUnpack mp sc p _ b) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d sc RNom rs1
        rs3 = bumpExpr rt d p rs2
     in rolesLeTrans
            (bumpTyMono rt d mp RNom rs)
            (rolesLeTrans (bumpTyMono rt d sc RNom rs1) (rolesLeTrans (bumpExprMono rt d p rs2) (bumpExprMono rt (Succ (Succ d)) b rs3)))
bumpExprMono rt d (EObservedField _ cur term) rs =
    rolesLeTrans (bumpExprMono rt d cur rs) (bumpExprMono rt d term (bumpExpr rt d cur rs))
bumpExprMono rt d (EPrivateField sc orig cur) rs =
    let rs1 = bumpTy rt d sc RNom rs
        rs2 = bumpExpr rt d orig rs1
     in rolesLeTrans (bumpTyMono rt d sc RNom rs) (rolesLeTrans (bumpExprMono rt d orig rs1) (bumpExprMono rt d cur rs2))
bumpExprMono rt d (EObservedCase sc p q r arms) rs =
    let rs1 = bumpTy rt d sc RNom rs
        rs2 = bumpExpr rt d p rs1
        rs3 = bumpExpr rt d q rs2
        rs4 = bumpTy rt d r RNom rs3
     in rolesLeTrans
            (bumpTyMono rt d sc RNom rs)
            ( rolesLeTrans
                (bumpExprMono rt d p rs1)
                (rolesLeTrans (bumpExprMono rt d q rs2) (rolesLeTrans (bumpTyMono rt d r RNom rs3) (bumpExprsMono rt (Succ (Succ d)) arms rs4)))
            )
bumpExprMono rt d (EUnpackNested sc p r arms) rs =
    let rs1 = bumpTy rt d sc RNom rs
        rs2 = bumpExpr rt d p rs1
        rs3 = bumpTy rt d r RNom rs2
     in rolesLeTrans
            (bumpTyMono rt d sc RNom rs)
            (rolesLeTrans (bumpExprMono rt d p rs1) (rolesLeTrans (bumpTyMono rt d r RNom rs2) (bumpExprsMono rt (Succ (Succ d)) arms rs3)))
bumpExprMono rt d (EUnpackCase sc p r arms) rs =
    let rs1 = bumpTy rt d sc RNom rs
        rs2 = bumpExpr rt d p rs1
        rs3 = bumpTy rt d r RNom rs2
     in rolesLeTrans
            (bumpTyMono rt d sc RNom rs)
            (rolesLeTrans (bumpExprMono rt d p rs1) (rolesLeTrans (bumpTyMono rt d r RNom rs2) (bumpExprsMono rt (Succ d) arms rs3)))
bumpExprMono rt d (EUnpackPack mp sc w e body) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d sc RNom rs1
        rs3 = bumpTy rt d w RNom rs2
        rs4 = bumpExpr rt d e rs3
     in rolesLeTrans
            (bumpTyMono rt d mp RNom rs)
            ( rolesLeTrans
                (bumpTyMono rt d sc RNom rs1)
                (rolesLeTrans (bumpTyMono rt d w RNom rs2) (rolesLeTrans (bumpExprMono rt d e rs3) (bumpExprMono rt (Succ (Succ d)) body rs4)))
            )
bumpExprMono rt d (ECon _ _ ts _ xs _ es) rs =
    let rs1 = bumpTys rt d ts RNom rs
        rs2 = bumpTys rt d xs RNom rs1
     in rolesLeTrans (bumpTysMono rt d ts RNom rs) (rolesLeTrans (bumpTysMono rt d xs RNom rs1) (bumpExprsMono rt d es rs2))
bumpExprMono rt d (ECaseMatch e r m u) rs =
    let rs1 = bumpExpr rt d e rs
        rs2 = bumpTy rt d r RNom rs1
        rs3 = bumpExpr rt d m rs2
     in rolesLeTrans
            (bumpExprMono rt d e rs)
            (rolesLeTrans (bumpTyMono rt d r RNom rs1) (rolesLeTrans (bumpExprMono rt d m rs2) (bumpExprMono rt d u rs3)))
bumpExprMono rt d (ECaseLit e r _ alts def) rs =
    let rs1 = bumpExpr rt d e rs
        rs2 = bumpTy rt d r RNom rs1
        rs3 = bumpExprs rt (Succ d) alts rs2
     in rolesLeTrans
            (bumpExprMono rt d e rs)
            (rolesLeTrans (bumpTyMono rt d r RNom rs1) (rolesLeTrans (bumpExprsMono rt (Succ d) alts rs2) (bumpExprMono rt (Succ d) def rs3)))
bumpExprMono rt d (ECase q e r alts) rs =
    let rs1 = bumpTy rt d q RNom rs
        rs2 = bumpExpr rt d e rs1
        rs3 = bumpTy rt d r RNom rs2
     in rolesLeTrans
            (bumpTyMono rt d q RNom rs)
            (rolesLeTrans (bumpExprMono rt d e rs1) (rolesLeTrans (bumpTyMono rt d r RNom rs2) (bumpExprsMono rt d alts rs3)))
bumpExprMono rt d (ECaseR q i e _ r alts) rs =
    let rs1 = bumpTy rt d q RNom rs
        rs2 = bumpTy rt d i RNom rs1
        rs3 = bumpExpr rt d e rs2
        rs4 = bumpTy rt d r RNom rs3
     in rolesLeTrans
            (bumpTyMono rt d q RNom rs)
            ( rolesLeTrans
                (bumpTyMono rt d i RNom rs1)
                (rolesLeTrans (bumpExprMono rt d e rs2) (rolesLeTrans (bumpTyMono rt d r RNom rs3) (bumpExprsMono rt d alts rs4)))
            )
bumpExprMono rt d (ELet mp ty a b) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d ty RNom rs1
        rs3 = bumpExpr rt d a rs2
     in rolesLeTrans
            (bumpTyMono rt d mp RNom rs)
            (rolesLeTrans (bumpTyMono rt d ty RNom rs1) (rolesLeTrans (bumpExprMono rt d a rs2) (bumpExprMono rt (Succ d) b rs3)))
bumpExprMono rt d (EFix a e) rs =
    rolesLeTrans (bumpTyMono rt d a RNom rs) (bumpExprMono rt (Succ d) e (bumpTy rt d a RNom rs))
bumpExprMono rt d (ETy t) rs = bumpTyMono rt d t RNom rs
bumpExprMono _ _ (ELit _) rs = rolesLeRefl rs
bumpExprMono rt d (EAbsurd r _) rs = bumpTyMono rt d r RNom rs
bumpExprMono rt d (ESizeOrdLam p b) rs =
    rolesLeTrans (bumpTyMono rt d p RNom rs) (bumpExprMono rt (Succ d) b (bumpTy rt d p RNom rs))
bumpExprMono rt d (ESizeSubLam a b0 b) rs =
    let rs1 = bumpTy rt d a RNom rs
        rs2 = bumpTy rt d b0 RNom rs1
     in rolesLeTrans (bumpTyMono rt d a RNom rs) (rolesLeTrans (bumpTyMono rt d b0 RNom rs1) (bumpExprMono rt (Succ d) b rs2))
bumpExprMono rt d (ESizeOrdApp f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (ESizeSubApp f _) rs = bumpExprMono rt d f rs
bumpExprMono rt d (EDelay _ i f g) rs =
    let rs1 = bumpTy rt d i RNom rs
        rs2 = bumpTy rt d f RNom rs1
     in rolesLeTrans (bumpTyMono rt d i RNom rs) (rolesLeTrans (bumpTyMono rt d f RNom rs1) (bumpExprMono rt d g rs2))
bumpExprMono rt d (EForce j _ e) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpTyMono rt d j RNom (bumpExpr rt d e rs))
bumpExprMono rt d (ECoerceSize e sc) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpSizeSubMono rt d sc (bumpExpr rt d e rs))
bumpExprMono rt d (ECloseCo tgt body) rs =
    rolesLeTrans (bumpCloseCoMono rt d tgt rs) (bumpExprMono rt (Succ d) body (bumpCloseCo rt d tgt rs))

-- | Monotonicity of 'bumpExprs'.
bumpExprsMono ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    RolesLe rs (bumpExprs rt d es rs)
bumpExprsMono _ _ [] rs = rolesLeRefl rs
bumpExprsMono rt d (e : es) rs =
    rolesLeTrans (bumpExprMono rt d e rs) (bumpExprsMono rt d es (bumpExpr rt d e rs))

-- | Monotonicity of 'bumpKinds'.
bumpKindsMono ::
    foreach (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (rsRev0 :: List Role) (rsRev :: List Role) ->
    RoleLen ks rs ->
    RolesLe rsRev0 rsRev ->
    RolesLe (revAppendRoles rs rsRev0) (bumpKinds rt ks rs rsRev)
bumpKindsMono _ [] [] _ _ RLNil le = le
bumpKindsMono rt (k : ks) (r : rs) rsRev0 rsRev (RLCons rl) le =
    bumpKindsMono
        rt
        ks
        rs
        (r : rsRev0)
        (r : bumpKind rt Zero k rsRev)
        rl
        (ListLECons (MkRoleLe (roleGeRefl r)) (rolesLeTrans le (bumpKindMono rt Zero k rsRev)))

-- | Monotonicity of 'bumpSlots'.
bumpSlotsMono :: foreach (rt :: RoleTable) (d :: Nat) (slots :: List Slot) (rs :: List Role) -> RolesLe rs (bumpSlots rt d slots rs)
bumpSlotsMono _ _ [] rs = rolesLeRefl rs
bumpSlotsMono rt d (SEx k : slots) rs =
    rolesLeTrans (bumpKindMono rt d k rs) (bumpSlotsMono rt (Succ d) slots (bumpKind rt d k rs))
bumpSlotsMono rt d (SEq k1 k2 (MkEqn l r) : slots) rs =
    let rs1 = bumpKind rt d k1 rs
        rs2 = bumpKind rt d k2 rs1
        rs3 = bumpTy rt d l RNom rs2
        rs4 = bumpTy rt d r RNom rs3
     in rolesLeTrans
            (bumpKindMono rt d k1 rs)
            ( rolesLeTrans
                (bumpKindMono rt d k2 rs1)
                ( rolesLeTrans
                    (bumpTyMono rt d l RNom rs2)
                    (rolesLeTrans (bumpTyMono rt d r RNom rs3) (bumpSlotsMono rt (Succ d) slots rs4))
                )
            )
bumpSlotsMono rt d (SEqR (MkEqn l r) : slots) rs =
    let rs1 = bumpTy rt d l RRep rs
        rs2 = bumpTy rt d r RRep rs1
     in rolesLeTrans
            (bumpTyMono rt d l RRep rs)
            (rolesLeTrans (bumpTyMono rt d r RRep rs1) (bumpSlotsMono rt d slots rs2))
bumpSlotsMono rt d (SPrimField _ : slots) rs = bumpSlotsMono rt d slots rs
bumpSlotsMono rt d (SSizeOrd _ _ l r : slots) rs =
    let rs1 = bumpTy rt d l RNom rs
        rs2 = bumpTy rt d r RNom rs1
     in rolesLeTrans
            (bumpTyMono rt d l RNom rs)
            (rolesLeTrans (bumpTyMono rt d r RNom rs1) (bumpSlotsMono rt d slots rs2))
bumpSlotsMono rt d (SField mp f : slots) rs =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d f (fieldSlotRole slots) rs1
     in rolesLeTrans (bumpTyMono rt d mp RNom rs) (rolesLeTrans (bumpTyMono rt d f (fieldSlotRole slots) rs1) (bumpSlotsMono rt (Succ d) slots rs2))

-- | Monotonicity of 'bumpCon'.
bumpConMono :: foreach (rt :: RoleTable) (c :: Con) (rs :: List Role) -> RolesLe rs (bumpCon rt c rs)
bumpConMono rt (MkCon slots) rs = bumpSlotsMono rt Zero slots rs

-- | Monotonicity of 'bumpCons'.
bumpConsMono :: foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) -> RolesLe rs (bumpCons rt cs rs)
bumpConsMono _ [] rs = rolesLeRefl rs
bumpConsMono rt (c : cs) rs =
    rolesLeTrans (bumpConMono rt c rs) (bumpConsMono rt cs (bumpCon rt c rs))

-- | Monotonicity of 'stepDecls'.
stepDeclsMono ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    ShapeDecls ds rts ->
    RoleTableLe rts (stepDecls rt ds rts)
stepDeclsMono _ [] [] SDNil = ListLENil
stepDeclsMono rt (MkDecl ks cs : ds) (rs : rts) (SDDecl rl rest) =
    let rs1 = bumpKinds rt ks rs []
        le = rolesLeTrans (bumpKindsMono rt ks rs [] [] rl ListLENil) (bumpConsMono rt cs rs1)
     in case revRolesInvol rs of
            Refl -> ListLECons (revRolesLe le) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkCoDecl ks cs : ds) (rs : rts) (SDCoDecl rl rest) =
    let rs1 = bumpKinds rt ks rs []
        le = rolesLeTrans (bumpKindsMono rt ks rs [] [] rl ListLENil) (bumpConsMono rt cs rs1)
     in case revRolesInvol rs of
            Refl -> ListLECons (revRolesLe le) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkFamilyDecl ks _ _ : ds) (rs : rts) (SDFamily rl rest) = ListLECons (belowNominal ks rs rl) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkIdxFamilyDecl ks _ _ _ : ds) (rs : rts) (SDIdxFamily rl rest) = ListLECons (belowNominal ks rs rl) (stepDeclsMono rt ds rts rest)
stepDeclsMono rt (MkNewDecl ks rep : ds) (rs : rts) (SDNew rl rest) =
    let rs1 = bumpKinds rt ks rs []
        le = rolesLeTrans (bumpKindsMono rt ks rs [] [] rl ListLENil) (bumpTyMono rt Zero rep RRep rs1)
     in case revRolesInvol rs of
            Refl -> ListLECons (revRolesLe le) (stepDeclsMono rt ds rts rest)

-- | 'bumpAt' stays below any sound role list.
bumpAtLe ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    Lookup rs' p r' ->
    RoleGe r' req ->
    RolesLe (bumpAt p req rs) rs'
bumpAtLe p req rs le l ge = case rs of
    [] -> case le of
        ListLENil -> case l of {}
    r : rs' -> case le of
        ListLECons (MkRoleLe g1) l1 -> case p of
            Zero -> case l of
                LHere -> ListLECons (MkRoleLe (maxRoleLub r req g1 ge)) l1
            Succ p' -> case l of
                LThere l' -> ListLECons (MkRoleLe g1) (bumpAtLe p' req rs' l1 l' ge)

-- | 'bumpVar' stays below any sound role list.
bumpVarLe ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    RolesLe rs rs' ->
    Lookup (prependNom d rs') x r' ->
    RoleGe r' req ->
    RolesLe (bumpVar d x req rs) rs'
bumpVarLe Zero p req rs le l ge = bumpAtLe p req rs le l ge
bumpVarLe (Succ _) Zero _ _ le _ _ = le
bumpVarLe (Succ d) (Succ x) req rs le (LThere l) ge = bumpVarLe d x req rs le l ge

{- Note [Upper bounds for inferred roles]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'bumpTyLe' knows the requested role. The 'RoleTy' evidence in 'bumpTyActLe'
uses the upper role. Pass 'notPhantGe' as a lazy argument so the 'RTPhant'
arm can eliminate the impossible witness directly. Other arms do not need
to inspect the role order just to exclude 'RTPhant'.

In 'bumpAppApplyLe', the upper list is nonempty. The order proof forces
the lower list to be nonempty too. 'splitRolesLe' keeps that inversion
outside the recursive group. Inspect the order and its head before the
retained list, as in the direct proof. A separate match on the list alone
can leave a pattern failure in the imported recursive group.
-}

-- | 'bumpTy' stays below any sound role table.
bumpTyLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d rs') t req' ->
    RolesLe (bumpTy rt d t req rs) rs'
bumpTyLe _ _ _ RPhant _ _ le _ _ = le
bumpTyLe rt d t RRep rs rtle le greq ok = bumpTyActLe rt d t RRep rs (notPhantGe NPRep greq) rtle le greq ok
bumpTyLe rt d t RNom rs rtle le greq ok = bumpTyActLe rt d t RNom rs (notPhantGe NPNom greq) rtle le greq ok

-- | Witness that a role is not 'RPhant'.
type NotPhant :: Role -> Type
data NotPhant r where
    NPRep :: NotPhant RRep
    NPNom :: NotPhant RNom

-- | 'RoleGe' carries 'NotPhant' upwards.
notPhantGe :: NotPhant req -> RoleGe req' req -> NotPhant req'
notPhantGe NPRep RGRep = NPRep
notPhantGe NPRep RGNom = NPNom
notPhantGe NPNom RGNom = NPNom

-- | 'bumpKind' stays below any sound role table.
bumpKindLe ::
    foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleKind rt' (prependNom d rs') k ->
    RolesLe (bumpKind rt d k rs) rs'
bumpKindLe rt d (KTy KClassSort h) rs rtle le (RKTySort rh) = bumpTyLe rt d h RNom rs rtle le RGNom rh
bumpKindLe rt d (KTy (KClassVal h) a) rs rtle le (RKTyVal rh ra) =
    bumpTyLe rt d a RNom (bumpTy rt d h RNom rs) rtle (bumpTyLe rt d h RNom rs rtle le RGNom rh) RGNom ra
bumpKindLe rt d (KFun m k1 k2) rs rtle le (RKFun rm rk1 rk2) =
    bumpTyLe rt d m RNom (bumpKind rt (Succ d) k2 (bumpKind rt d k1 rs)) rtle (bumpKindLe rt (Succ d) k2 (bumpKind rt d k1 rs) rtle (bumpKindLe rt d k1 rs rtle le rk1) rk2) RGNom rm
bumpKindLe rt d (KCoFun t1 t2 k) rs rtle le (RKCoFun r1 r2 rk) =
    let le1 = bumpTyLe rt d t1 RNom rs rtle le RGNom r1
        rs1 = bumpTy rt d t1 RNom rs
        le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 RGNom r2
     in bumpKindLe rt (Succ d) k (bumpTy rt d t2 RNom rs1) rtle le2 rk

-- | One spine step stays below a sound role table when the argument is nominal.
bumpAppStepLe ::
    foreach (rt :: RoleTable) (d :: Nat) (a :: Ty) (req :: Role) (res :: BumpSpineRes) ->
    RoleTableLe rt rt' ->
    RolesLe (bumpSpineRoles res) rs' ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d rs') a (composeRole req' RNom) ->
    RolesLe (bumpSpineRoles (bumpAppStep rt d a req res)) rs'
bumpAppStepLe rt d a req (MkBumpSpine (Just (r : _)) rs1) rtle le greq ra =
    bumpTyLe rt d a (composeRole req r) rs1 rtle le (composeRoleMono greq (RGNom :: RoleGe RNom r)) ra
bumpAppStepLe rt d a req (MkBumpSpine (Just []) rs1) rtle le greq ra =
    bumpTyLe rt d a (composeRole req RNom) rs1 rtle le (composeRoleMono greq (RGNom :: RoleGe RNom RNom)) ra
bumpAppStepLe rt d a req (MkBumpSpine Nothing rs1) rtle le greq ra =
    bumpTyLe rt d a (composeRole req RNom) rs1 rtle le (composeRoleMono greq (RGNom :: RoleGe RNom RNom)) ra

-- | Split @applyTyArgs f us@ using a 'RoleArgs' spine witness on @us@.
roleArgsSplit ::
    forall rt' rs' f us drs' req'.
    Is (applyTyArgs f us) ->
    RoleArgs rt' rs' us drs' req' ->
    Is2 f us
roleArgsSplit (Is f) RANil = Is2 f []
roleArgsSplit it (RACons _ rargs) = case roleArgsSplit it rargs of
    Is2 (TApp f u) us -> Is2 f (u : us)

-- | A role order with a nonempty upper list also has a nonempty lower list.
type HeadLe :: List Role -> Role -> List Role -> Type
data HeadLe rs r' rs' where
    MkHeadLe :: Is2 r rs -> RoleGe r' r -> RolesLe rs rs' -> HeadLe (r : rs) r' rs'

-- | Recover the two bounds from one ordered pair of nonempty role lists.
{-# NOINLINE splitRolesLe #-}
splitRolesLe :: RolesLe rs (r' : rs') -> Is rs -> HeadLe rs r' rs'
splitRolesLe (ListLECons (MkRoleLe gr) rest) (Is (r : rs)) = MkHeadLe (Is2 r rs) gr rest

-- | Walking a curried constructor prefix stays below any sound role table.
bumpAppApplyLe ::
    foreach (rt :: RoleTable) (d :: Nat) (f :: Ty) (us :: List Ty) (drs :: List Role) (req :: Role) (rs :: List Role) (rs0 :: List Role) ->
    bumpApp rt d f req rs :~: MkBumpSpine (Just drs) rs0 ->
    RoleTableLe rt rt' ->
    RolesLe rs0 rs' ->
    RoleGe req' req ->
    RolesLe drs drs' ->
    RoleArgs rt' (prependNom d rs') us drs' req' ->
    RolesLe (bumpSpineRoles (bumpApp rt d (applyTyArgs f us) req rs)) rs'
bumpAppApplyLe _ _ _ [] _ _ _ _ eq _ le0 _ _ RANil = case eq of
    Refl -> le0
bumpAppApplyLe rt d f (u : us) drs req rs rs0 eq rtle le0 greq drle (RACons ru rargs) = case splitRolesLe drle (Is drs) of
    MkHeadLe (Is2 r drs1) gr drle' ->
        let le1 = bumpTyLe rt d u (composeRole req r) rs0 rtle le0 (composeRoleMono greq gr) ru
         in case eq of
                Refl ->
                    bumpAppApplyLe
                        rt
                        d
                        (TApp f u)
                        us
                        drs1
                        req
                        rs
                        (bumpTy rt d u (composeRole req r) rs0)
                        Refl
                        rtle
                        le1
                        greq
                        drle'
                        rargs

-- | 'bumpTyAct' stays below any sound role table.
bumpTyActLe ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    NotPhant req' ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleGe req' req ->
    RoleTy rt' (prependNom d rs') t req' ->
    RolesLe (bumpTyAct rt d t req rs) rs'
bumpTyActLe rt d t req rs np rtle le greq ok = case ok of
    RTPhant -> case np of {}
    RTSort -> case t of TSort -> le
    RTTypeHead rr -> case t of TTypeHead _ r -> bumpTyLe rt d r RNom rs rtle le RGNom rr
    RTLevity -> case t of TLevity -> le
    RTLevVal -> case t of TLevVal _ -> le
    RTRuntimeRep -> case t of TRuntimeRep -> le
    RTRepBoxed rl -> case t of TRepBoxed l -> bumpTyLe rt d l RNom rs rtle le RGNom rl
    RTRepScalar -> case t of TRepScalar _ -> le
    RTRepTuple rrs -> case t of TRepTuple reps -> bumpTysLe rt d reps RNom rs rtle le RGNom rrs
    RTRepSum rrs -> case t of TRepSum reps -> bumpTysLe rt d reps RNom rs rtle le RGNom rrs
    RTStatePrim rs' -> case t of TStatePrim s -> bumpTyLe rt d s RNom rs rtle le RGNom rs'
    RTUTuple rreps rts -> case t of
        TUnboxedTuple reps ts ->
            let rs1 = bumpTys rt d reps RNom rs
                le1 = bumpTysLe rt d reps RNom rs rtle le RGNom rreps
             in bumpTysLe rt d ts req rs1 rtle le1 greq rts
    RTUSum rreps rts -> case t of
        TUnboxedSum reps ts ->
            let rs1 = bumpTys rt d reps RNom rs
                le1 = bumpTysLe rt d reps RNom rs rtle le RGNom rreps
             in bumpTysLe rt d ts req rs1 rtle le1 greq rts
    RTMatchability -> le
    RTMultiplicity -> le
    RTMultOne -> le
    RTMultMany -> le
    RTMultMul rp rq -> case t of
        TMultMul p q ->
            let rs1 = bumpTy rt d p RNom rs
                le1 = bumpTyLe rt d p RNom rs rtle le RGNom rp
             in bumpTyLe rt d q RNom rs1 rtle le1 RGNom rq
    RTSize -> le
    RTExtSize -> le
    RTSize0 -> le
    RTSizeUp ri -> case t of
        TSizeUp i -> bumpTyLe rt d i RNom rs rtle le RGNom ri
    RTSizeMax ri rj -> case t of
        TSizeMax i j ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d j RNom rs1 rtle le1 RGNom rj
    RTSizeFin ri -> case t of
        TSizeFin i -> bumpTyLe rt d i RNom rs rtle le RGNom ri
    RTSizeInfty -> le
    RTSizeLt ri rj -> case t of
        TSizeLt _ i j ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d j RNom rs1 rtle le1 RGNom rj
    RTSizeLe ri rj -> case t of
        TSizeLe _ i j ->
            let rs1 = bumpTy rt d i RNom rs
                le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
             in bumpTyLe rt d j RNom rs1 rtle le1 RGNom rj
    RTSizeSub ra rb -> case t of
        TSizeSub a b ->
            let rs1 = bumpTy rt d a RNom rs
                le1 = bumpTyLe rt d a RNom rs rtle le RGNom ra
             in bumpTyLe rt d b RNom rs1 rtle le1 RGNom rb
    RTDelayed rmf ri rf -> case t of
        TDelayed _ mf i f ->
            let rs1 = bumpTy rt d mf RNom rs
                le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
                rs2 = bumpTy rt d i RNom rs1
                le2 = bumpTyLe rt d i RNom rs1 rtle le1 RGNom ri
             in bumpTyLe rt d f RNom rs2 rtle le2 RGNom rf
    RTSizeArr rp rb -> case t of
        TSizeArr p b ->
            let rs1 = bumpTy rt d p RNom rs
                le1 = bumpTyLe rt d p RNom rs rtle le RGNom rp
             in bumpTyLe rt d b req rs1 rtle le1 greq rb
    RTVar l g -> case t of
        TVar x -> bumpVarLe d x req rs le l (roleGeTrans g greq)
    RTArr rm rmp rh1 rh2 ra rb -> case t of
        TArr _ m mp h1 h2 a b ->
            let rs1 = bumpTy rt d a req rs
                le1 = bumpTyLe rt d a req rs rtle le greq ra
                rs2 = bumpTy rt d b req rs1
                le2 = bumpTyLe rt d b req rs1 rtle le1 greq rb
                rs3 = bumpTy rt d m RNom rs2
                le3 = bumpTyLe rt d m RNom rs2 rtle le2 RGNom rm
                rs4 = bumpTy rt d mp RNom rs3
                le4 = bumpTyLe rt d mp RNom rs3 rtle le3 RGNom rmp
                rs5 = bumpTy rt d h1 RNom rs4
                le5 = bumpTyLe rt d h1 RNom rs4 rtle le4 RGNom rh1
             in bumpTyLe rt d h2 RNom rs5 rtle le5 RGNom rh2
    RTAll rm rk rb -> case t of
        TAll _ m k b -> bumpTyLe rt d m RNom (bumpTy rt (Succ d) b req (bumpKind rt d k rs)) rtle (bumpTyLe rt (Succ d) b req (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) greq rb) RGNom rm
    RTExists rk rb -> case t of
        TExists _ k b -> bumpTyLe rt (Succ d) b req (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) greq rb
    RTPi rmp ra rb -> case t of
        TPi _ _ mp a b ->
            let rs1 = bumpTy rt d a RNom rs
                le1 = bumpTyLe rt d a RNom rs rtle le RGNom ra
                rs2 = bumpTy rt (Succ d) b req rs1
                le2 = bumpTyLe rt (Succ d) b req rs1 rtle le1 greq rb
             in bumpTyLe rt d mp RNom rs2 rtle le2 RGNom rmp
    RTCoArr rk1 rk2 r1 r2 rb -> case t of
        TCoArr k1 k2 t1 t2 b ->
            let le1 = bumpKindLe rt d k1 rs rtle le rk1
                rs1 = bumpKind rt d k1 rs
                le2 = bumpKindLe rt d k2 rs1 rtle le1 rk2
                rs2 = bumpKind rt d k2 rs1
                le3 = bumpTyLe rt d t1 RNom rs2 rtle le2 RGNom r1
                rs3 = bumpTy rt d t1 RNom rs2
                le4 = bumpTyLe rt d t2 RNom rs3 rtle le3 RGNom r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 RNom rs3) rtle le4 greq rb
    RTCoArrR r1 r2 rb -> case t of
        TCoArrR t1 t2 b ->
            let le1 = bumpTyLe rt d t1 req rs rtle le greq r1
                rs1 = bumpTy rt d t1 req rs
                le2 = bumpTyLe rt d t2 req rs1 rtle le1 greq r2
             in bumpTyLe rt (Succ d) b req (bumpTy rt d t2 req rs1) rtle le2 greq rb
    RTSolo ra -> case t of
        TSolo a -> bumpTyLe rt d a req rs rtle le greq ra
    RTPrim -> case t of
        TPrim _ -> le
    RTCon -> case t of
        TCon _ -> le
    RTApp rf ra -> case t of
        TApp f a ->
            let leF = bumpTyActLe rt d f req rs np rtle le greq rf
             in bumpAppStepLe rt d a req (bumpApp rt d f req rs) rtle leF greq ra
    RTDApp (l :: Lookup rt' dc0 drs0) rargs -> case roleArgsSplit @_ @_ @(TCon dc0) (Is t) rargs of
        Is2 (TCon dc) us ->
            bumpAppApplyLe
                rt
                d
                (TCon dc)
                us
                (rolesOf rt dc)
                req
                rs
                rs
                Refl
                rtle
                le
                greq
                (roleTableLeLookup rt dc rtle l)
                rargs
    RTCApp rf -> case t of
        TCApp f _ -> bumpTyLe rt d f req rs rtle le greq rf
    RTCast rt0 -> case t of
        TCast u _ -> bumpTyLe rt d u req rs rtle le greq rt0
    RTFamily rargs -> case t of
        TFam _ args -> bumpTysLe rt d args RNom rs rtle le RGNom rargs
    RTPro rts rfs -> case t of
        TPro _ _ ts fs ->
            bumpTysLe rt d fs RNom (bumpTys rt d ts RNom rs) rtle (bumpTysLe rt d ts RNom rs rtle le RGNom rts) RGNom rfs
    RTHidden re -> case t of THidden e -> bumpExprLe rt d e rs rtle le re
    RTTm re -> case t of
        TTm e -> bumpExprLe rt d e rs rtle le re

-- | 'bumpTys' stays below any sound role table.
bumpTysLe ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleGe req' req ->
    RoleTys rt' (prependNom d rs') us req' ->
    RolesLe (bumpTys rt d us req rs) rs'
bumpTysLe _ _ [] _ _ _ le _ RTysNil = le
bumpTysLe rt d (u : us) req rs rtle le greq (RTysCons ru rtys) =
    bumpTysLe
        rt
        d
        us
        req
        (bumpTy rt d u req rs)
        rtle
        (bumpTyLe rt d u req rs rtle le greq ru)
        greq
        rtys

-- | 'bumpSubMult' stays below any sound role table.
bumpSubMultLe ::
    foreach (rt :: RoleTable) (d :: Nat) (sc :: SubMultCo) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleSubMultCo rt' (prependNom d rs') sc ->
    RolesLe (bumpSubMult rt d sc rs) rs'
bumpSubMultLe _ _ (SMCoRefl _) _ _ le RSMRefl = le
bumpSubMultLe rt d (SMCoOne _ mf w ha hb a b) rs rtle le (RSMOne rmf rw rha rhb ra rb) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpTy rt d w RNom rs1
        le2 = bumpTyLe rt d w RNom rs1 rtle le1 RGNom rw
        rs3 = bumpTy rt d ha RNom rs2
        le3 = bumpTyLe rt d ha RNom rs2 rtle le2 RGNom rha
        rs4 = bumpTy rt d hb RNom rs3
        le4 = bumpTyLe rt d hb RNom rs3 rtle le3 RGNom rhb
        rs5 = bumpTy rt d a RNom rs4
        le5 = bumpTyLe rt d a RNom rs4 rtle le4 RGNom ra
     in bumpTyLe rt d b RNom rs5 rtle le5 RGNom rb
bumpSubMultLe rt d (SMCoArr _ mf mp ha hb c1 c2) rs rtle le (RSMArr rmf rmp rha rhb rc1 rc2) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpTy rt d mp RNom rs1
        le2 = bumpTyLe rt d mp RNom rs1 rtle le1 RGNom rmp
        rs3 = bumpTy rt d ha RNom rs2
        le3 = bumpTyLe rt d ha RNom rs2 rtle le2 RGNom rha
        rs4 = bumpTy rt d hb RNom rs3
        le4 = bumpTyLe rt d hb RNom rs3 rtle le3 RGNom rhb
        rs5 = bumpSubMult rt d c1 rs4
        le5 = bumpSubMultLe rt d c1 rs4 rtle le4 rc1
     in bumpSubMultLe rt d c2 rs5 rtle le5 rc2
bumpSubMultLe rt d (SMCoAll _ mf k c) rs rtle le (RSMAll rmf rk rc) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpKind rt d k rs1
        le2 = bumpKindLe rt d k rs1 rtle le1 rk
     in bumpSubMultLe rt (Succ d) c rs2 rtle le2 rc
bumpSubMultLe rt d (SMCoPi _ _ mp a c) rs rtle le (RSMPi rmp ra rc) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d a RNom rs1
        le2 = bumpTyLe rt d a RNom rs1 rtle le1 RGNom ra
     in bumpSubMultLe rt (Succ d) c rs2 rtle le2 rc
bumpSubMultLe rt d (SMCoTrans c1 c2) rs rtle le (RSMTrans rc1 rc2) =
    bumpSubMultLe rt d c2 (bumpSubMult rt d c1 rs) rtle (bumpSubMultLe rt d c1 rs rtle le rc1) rc2

-- | 'bumpSizeSub' stays below any sound role table.
bumpSizeSubLe ::
    foreach (rt :: RoleTable) (d :: Nat) (sc :: SizeSubEv) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleSizeSubEv rt' (prependNom d rs') sc ->
    RolesLe (bumpSizeSub rt d sc rs) rs'
bumpSizeSubLe _ d (SSubVar x) rs _ le (RSSubVar l g) = bumpVarLe d x RNom rs le l g
bumpSizeSubLe rt d (SubCast c _) rs rtle le (RSSubCast rc) = bumpSizeSubLe rt d c rs rtle le rc
bumpSizeSubLe rt d (SubRefl a) rs rtle le (RSSubRefl ra) = bumpTyLe rt d a RNom rs rtle le RGNom ra
bumpSizeSubLe rt d (SubTrans s1 s2) rs rtle le (RSSubTrans r1 r2) =
    bumpSizeSubLe rt d s2 (bumpSizeSub rt d s1 rs) rtle (bumpSizeSubLe rt d s1 rs rtle le r1) r2
bumpSizeSubLe rt d (SubFun _ mf mp s1 s2) rs rtle le (RSSubFun rmf rmp r1 r2) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpTy rt d mp RNom rs1
        le2 = bumpTyLe rt d mp RNom rs1 rtle le1 RGNom rmp
        rs3 = bumpSizeSub rt d s1 rs2
        le3 = bumpSizeSubLe rt d s1 rs2 rtle le2 r1
     in bumpSizeSubLe rt d s2 rs3 rtle le3 r2
bumpSizeSubLe rt d (SubDelay _ i k f h _ pw) rs rtle le (RSSubDelay ri rk rf rh rpw) =
    let rs1 = bumpTy rt d i RNom rs
        le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
        rs2 = bumpTy rt d k RNom rs1
        le2 = bumpTyLe rt d k RNom rs1 rtle le1 RGNom rk
        rs3 = bumpTy rt d f RNom rs2
        le3 = bumpTyLe rt d f RNom rs2 rtle le2 RGNom rf
        rs4 = bumpTy rt d h RNom rs3
        le4 = bumpTyLe rt d h RNom rs3 rtle le3 RGNom rh
     in bumpSizeSubLe rt (Succ (Succ d)) pw rs4 rtle le4 rpw
bumpSizeSubLe rt d (SubCov _ _ pre post i j _) rs rtle le (RSSubCov rpre rpost ri rj) =
    let rs1 = bumpTys rt d pre RNom rs
        le1 = bumpTysLe rt d pre RNom rs rtle le RGNom rpre
        rs2 = bumpTys rt d post RNom rs1
        le2 = bumpTysLe rt d post RNom rs1 rtle le1 RGNom rpost
        rs3 = bumpTy rt d i RNom rs2
        le3 = bumpTyLe rt d i RNom rs2 rtle le2 RGNom ri
     in bumpTyLe rt d j RNom rs3 rtle le3 RGNom rj
bumpSizeSubLe rt d (SubContra _ _ pre post i j _) rs rtle le (RSSubContra rpre rpost ri rj) =
    let rs1 = bumpTys rt d pre RNom rs
        le1 = bumpTysLe rt d pre RNom rs rtle le RGNom rpre
        rs2 = bumpTys rt d post RNom rs1
        le2 = bumpTysLe rt d post RNom rs1 rtle le1 RGNom rpost
        rs3 = bumpTy rt d i RNom rs2
        le3 = bumpTyLe rt d i RNom rs2 rtle le2 RGNom ri
     in bumpTyLe rt d j RNom rs3 rtle le3 RGNom rj

-- | 'bumpCloseCo' stays below any sound role table.
bumpCloseCoLe ::
    foreach (rt :: RoleTable) (d :: Nat) (tgt :: CloseCoTarget) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleCloseCoTarget rt' (prependNom d rs') tgt ->
    RolesLe (bumpCloseCo rt d tgt rs) rs'
bumpCloseCoLe rt d (CCTCon _ pre post _) rs rtle le (RCCTCon rpre rpost) =
    let rs1 = bumpTys rt d pre RNom rs
        le1 = bumpTysLe rt d pre RNom rs rtle le RGNom rpre
     in bumpTysLe rt d post RNom rs1 rtle le1 RGNom rpost
bumpCloseCoLe rt d (CCTDelay mf fn) rs rtle le (RCCTDelay rmf rfn) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
     in bumpTyLe rt d fn RNom rs1 rtle le1 RGNom rfn
bumpCloseCoLe rt d (CCTArr _ mf mp a tgt) rs rtle le (RCCTArr rmf rmp ra rtgt) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpTy rt d mp RNom rs1
        le2 = bumpTyLe rt d mp RNom rs1 rtle le1 RGNom rmp
        rs3 = bumpTy rt d a RNom rs2
        le3 = bumpTyLe rt d a RNom rs2 rtle le2 RGNom ra
     in bumpCloseCoLe rt d tgt rs3 rtle le3 rtgt

-- | 'bumpRArgs' stays below any sound role table.
bumpRArgsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (rargs :: List RArg) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleRArgs rt' (prependNom d rs') rargs ->
    RolesLe (bumpRArgs rt d rargs rs) rs'
bumpRArgsLe _ _ [] _ _ le RRANil = le
bumpRArgsLe rt d (RANom _ : rest) rs rtle le (RRANom rr) = bumpRArgsLe rt d rest rs rtle le rr
bumpRArgsLe rt d (RARep r : rest) rs rtle le (RRARep rr rrest) =
    bumpRArgsLe rt d rest (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) rrest
bumpRArgsLe rt d (RAPhant t1 t2 : rest) rs rtle le (RRAPhant r1 r2 rrest) =
    let rs1 = bumpTy rt d t1 RNom rs
        le1 = bumpTyLe rt d t1 RNom rs rtle le RGNom r1
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 RGNom r2
     in bumpRArgsLe rt d rest rs2 rtle le2 rrest
bumpRArgsLe rt d (RASizeOrd _ : rest) rs rtle le (RRASizeOrd rr) = bumpRArgsLe rt d rest rs rtle le rr
bumpRArgsLe rt d (RASizeSub sc : rest) rs rtle le (RRASizeSub rsc rrest) =
    bumpRArgsLe rt d rest (bumpSizeSub rt d sc rs) rtle (bumpSizeSubLe rt d sc rs rtle le rsc) rrest

-- | 'bumpRCo' stays below any sound role table.
bumpRCoLe ::
    foreach (rt :: RoleTable) (d :: Nat) (rco :: RCo) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleRCo rt' (prependNom d rs') rco ->
    RolesLe (bumpRCo rt d rco rs) rs'
bumpRCoLe rt d (RCoRefl t) rs rtle le (RRCRefl rt0) = bumpTyLe rt d t RNom rs rtle le RGNom rt0
bumpRCoLe _ d (RCoVar x) rs _ le (RRCVar l g) = bumpVarLe d x RNom rs le l g
bumpRCoLe rt d (RCoRCoArrR r) rs rtle le (RRCCoArrRR rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoRCoArrL r) rs rtle le (RRCCoArrLR rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoSym r) rs rtle le (RRCSym rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoTrans r1 r2) rs rtle le (RRCTrans rr1 rr2) =
    bumpRCoLe rt d r2 (bumpRCo rt d r1 rs) rtle (bumpRCoLe rt d r1 rs rtle le rr1) rr2
bumpRCoLe _ _ (RCoSub _) _ _ le RRCSub = le
bumpRCoLe rt d (RCoNew _ ts) rs rtle le (RRCNew rts) = bumpTysLe rt d ts RNom rs rtle le RGNom rts
bumpRCoLe rt d (RCoArr _ mf _ r1 r2) rs rtle le (RRCArr rmf rr1 rr2) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpRCo rt d r1 rs1
        le2 = bumpRCoLe rt d r1 rs1 rtle le1 rr1
     in bumpRCoLe rt d r2 rs2 rtle le2 rr2
bumpRCoLe rt d (RCoAll _ mf k r) rs rtle le (RRCAll rmf rk rr) =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = bumpTyLe rt d mf RNom rs rtle le RGNom rmf
        rs2 = bumpKind rt d k rs1
        le2 = bumpKindLe rt d k rs1 rtle le1 rk
     in bumpRCoLe rt (Succ d) r rs2 rtle le2 rr
bumpRCoLe rt d (RCoAllD _ _ _ rb) rs rtle le (RRCAllD rrb) = bumpRCoLe rt (Succ d) rb rs rtle le rrb
bumpRCoLe rt d (RCoExists _ r) rs rtle le (RRCExists rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoReplay _ _ orig cur) rs rtle le (RRCReplay r1 r2) =
    bumpExprLe rt d cur (bumpExpr rt d orig rs) rtle (bumpExprLe rt d orig rs rtle le r1) r2
bumpRCoLe rt d (RCoPackPush _ _ pkg co) rs rtle le (RRCPackPush rp rc) =
    bumpRCoLe rt d co (bumpExpr rt d pkg rs) rtle (bumpExprLe rt d pkg rs rtle le rp) rc
bumpRCoLe rt d (RCoPi _ _ _ mp a r) rs rtle le (RRCPi rmp ra rr) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d a RNom rs1
        le2 = bumpTyLe rt d a RNom rs1 rtle le1 RGNom ra
     in bumpRCoLe rt (Succ d) r rs2 rtle le2 rr
bumpRCoLe rt d (RCoPiD _ _ _ _ _ c2) rs rtle le (RRCPiD rc2) = bumpRCoLe rt (Succ d) c2 rs rtle le rc2
bumpRCoLe rt d (RCoCon _ rargs) rs rtle le (RRCCon ra) = bumpRArgsLe rt d rargs rs rtle le ra
bumpRCoLe rt d (RCoApp r _) rs rtle le (RRCApp rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoFunDom r) rs rtle le (RRCFunDom rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoFunInst r e) rs rtle le (RRCFunInst rr re) =
    bumpExprLe rt d e (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) re
bumpRCoLe rt d (RCoDom r) rs rtle le (RRCDom rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoCod r) rs rtle le (RRCCod rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoSoloField r) rs rtle le (RRCSoloField rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoInst r t) rs rtle le (RRCInst rr rt0) =
    bumpTyLe rt d t RNom (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) RGNom rt0
bumpRCoLe rt d (RCoInstK r t) rs rtle le (RRCInstK rr rt0) =
    bumpTyLe rt d t RNom (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) RGNom rt0
bumpRCoLe rt d (RCoInstArr r t) rs rtle le (RRCInstArr rr rt0) =
    bumpTyLe rt d t RNom (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) RGNom rt0
bumpRCoLe rt d (RCoPiDom r) rs rtle le (RRCPiDom rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoInstR r e) rs rtle le (RRCInstR rr re) =
    bumpExprLe rt d e (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) re
bumpRCoLe rt d (RCoCoInst r _) rs rtle le (RRCCoInst rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoRCoInst r1 r2) rs rtle le (RRCCoInstR rr1 rr2) =
    bumpRCoLe rt d r2 (bumpRCo rt d r1 rs) rtle (bumpRCoLe rt d r1 rs rtle le rr1) rr2
bumpRCoLe rt d (RCoField _ _ xs kos es r) rs rtle le (RRCField rxs rkos res rr) =
    let rs1 = bumpTys rt d xs RNom rs
        le1 = bumpTysLe rt d xs RNom rs rtle le RGNom rxs
        rs2 = bumpRArgs rt d kos rs1
        le2 = bumpRArgsLe rt d kos rs1 rtle le1 rkos
        rs3 = bumpExprs rt d es rs2
        le3 = bumpExprsLe rt d es rs2 rtle le2 res
     in bumpRCoLe rt d r rs3 rtle le3 rr
bumpRCoLe rt d (RCoSizeArr _ r) rs rtle le (RRCSizeArr rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoSizeArrCod r) rs rtle le (RRCSizeArrCod rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoUTuple reps rcos) rs rtle le (RRCUTuple rreps rrcos) =
    let rs1 = bumpTys rt d reps RNom rs
        le1 = bumpTysLe rt d reps RNom rs rtle le RGNom rreps
     in bumpRCosLe rt d rcos rs1 rtle le1 rrcos
bumpRCoLe rt d (RCoUTupleElem _ r) rs rtle le (RRCUTupleElem rr) = bumpRCoLe rt d r rs rtle le rr
bumpRCoLe rt d (RCoUSum reps rcos) rs rtle le (RRCUSum rreps rrcos) =
    let rs1 = bumpTys rt d reps RNom rs
        le1 = bumpTysLe rt d reps RNom rs rtle le RGNom rreps
     in bumpRCosLe rt d rcos rs1 rtle le1 rrcos
bumpRCoLe rt d (RCoUSumElem _ r) rs rtle le (RRCUSumElem rr) = bumpRCoLe rt d r rs rtle le rr

-- | 'bumpRCos' stays below any sound role table.
bumpRCosLe ::
    foreach (rt :: RoleTable) (d :: Nat) (rcos :: List RCo) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleRCos rt' (prependNom d rs') rcos ->
    RolesLe (bumpRCos rt d rcos rs) rs'
bumpRCosLe _ _ [] _ _ le RRCsNil = le
bumpRCosLe rt d (r : rcos) rs rtle le (RRCsCons rr rest) =
    bumpRCosLe rt d rcos (bumpRCo rt d r rs) rtle (bumpRCoLe rt d r rs rtle le rr) rest

-- | 'bumpExpr' stays below any sound role table.
bumpExprLe ::
    foreach (rt :: RoleTable) (d :: Nat) (e :: Expr) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleExpr rt' (prependNom d rs') e ->
    RolesLe (bumpExpr rt d e rs) rs'
bumpExprLe _ _ (EMatch _) _ _ le REMatch = le
bumpExprLe _ _ EMultOne _ _ le REMultOne = le
bumpExprLe _ _ EMultMany _ _ le REMultMany = le
bumpExprLe rt d (EMultMul p q) rs rtle le (REMultMul rp rq) =
    bumpExprLe rt d q (bumpExpr rt d p rs) rtle (bumpExprLe rt d p rs rtle le rp) rq
bumpExprLe _ _ ESize0 _ _ le RESize0 = le
bumpExprLe rt d (ESizeUp i) rs rtle le (RESizeUp ri) = bumpExprLe rt d i rs rtle le ri
bumpExprLe rt d (ESizeMax i j) rs rtle le (RESizeMax ri rj) =
    bumpExprLe rt d j (bumpExpr rt d i rs) rtle (bumpExprLe rt d i rs rtle le ri) rj
bumpExprLe rt d (ESizeFin i) rs rtle le (RESizeFin ri) = bumpExprLe rt d i rs rtle le ri
bumpExprLe _ _ ESizeInfty _ _ le RESizeInfty = le
bumpExprLe _ d (EVar x) rs _ le (REVar l g) = bumpVarLe d x RNom rs le l g
bumpExprLe rt d (ELam _ mp a b) rs rtle le (RELam rmp ra rb) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d a RNom rs1
        le2 = bumpTyLe rt d a RNom rs1 rtle le1 RGNom ra
     in bumpExprLe rt (Succ d) b rs2 rtle le2 rb
bumpExprLe rt d (ELamR _ _ mp a b) rs rtle le (RELamR rmp ra rb) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d a RNom rs1
        le2 = bumpTyLe rt d a RNom rs1 rtle le1 RGNom ra
     in bumpExprLe rt (Succ d) b rs2 rtle le2 rb
bumpExprLe rt d (ESolo e) rs rtle le (RESolo re) = bumpExprLe rt d e rs rtle le re
bumpExprLe rt d (ECaseSolo e arm) rs rtle le (RECaseSolo re ra) =
    bumpExprLe rt d arm (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) ra
bumpExprLe rt d (EIntAdd _ f a) rs rtle le (REIntAdd rf ra) =
    bumpExprLe rt d a (bumpExpr rt d f rs) rtle (bumpExprLe rt d f rs rtle le rf) ra
bumpExprLe rt d (EPrimOp1 _ _ a) rs rtle le (REPrimOp1 ra) = bumpExprLe rt d a rs rtle le ra
bumpExprLe rt d (EPrimOp2 _ _ a b) rs rtle le (REPrimOp2 ra rb) =
    bumpExprLe rt d b (bumpExpr rt d a rs) rtle (bumpExprLe rt d a rs rtle le ra) rb
bumpExprLe rt d (EUTuple reps ts es) rs rtle le (REUTuple rreps rts res) =
    let rs1 = bumpTys rt d reps RNom rs
        le1 = bumpTysLe rt d reps RNom rs rtle le RGNom rreps
        rs2 = bumpTys rt d ts RNom rs1
        le2 = bumpTysLe rt d ts RNom rs1 rtle le1 RGNom rts
     in bumpExprsLe rt d es rs2 rtle le2 res
bumpExprLe rt d (ECaseUTuple e r arm) rs rtle le (RECaseUTuple re rr rarm) =
    let rs1 = bumpExpr rt d e rs
        le1 = bumpExprLe rt d e rs rtle le re
        rs2 = bumpTy rt d r RNom rs1
        le2 = bumpTyLe rt d r RNom rs1 rtle le1 RGNom rr
     in bumpExprLe rt d arm rs2 rtle le2 rarm
bumpExprLe rt d (EUSum reps ts _ e) rs rtle le (REUSum rreps rts re) =
    let rs1 = bumpTys rt d reps RNom rs
        le1 = bumpTysLe rt d reps RNom rs rtle le RGNom rreps
        rs2 = bumpTys rt d ts RNom rs1
        le2 = bumpTysLe rt d ts RNom rs1 rtle le1 RGNom rts
     in bumpExprLe rt d e rs2 rtle le2 re
bumpExprLe rt d (ECaseUSum e r arms) rs rtle le (RECaseUSum re rr rarms) =
    let rs1 = bumpExpr rt d e rs
        le1 = bumpExprLe rt d e rs rtle le re
        rs2 = bumpTy rt d r RNom rs1
        le2 = bumpTyLe rt d r RNom rs1 rtle le1 RGNom rr
     in bumpExprsLe rt d arms rs2 rtle le2 rarms
bumpExprLe rt d (EApp f a) rs rtle le (REApp rf ra) =
    bumpExprLe rt d a (bumpExpr rt d f rs) rtle (bumpExprLe rt d f rs rtle le rf) ra
bumpExprLe rt d (ETLam _ k b) rs rtle le (RETLam rk rb) =
    bumpExprLe rt (Succ d) b (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) rb
bumpExprLe rt d (ETApp e t) rs rtle le (RETApp re rt0) =
    bumpTyLe rt d t RNom (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) RGNom rt0
bumpExprLe rt d (ECoLam t1 t2 b) rs rtle le (RECoLam r1 r2 rb) =
    let rs1 = bumpTy rt d t1 RNom rs
        le1 = bumpTyLe rt d t1 RNom rs rtle le RGNom r1
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 RGNom r2
     in bumpExprLe rt (Succ d) b rs2 rtle le2 rb
bumpExprLe rt d (ECoLamR t1 t2 b) rs rtle le (RECoLamR r1 r2 rb) =
    let rs1 = bumpTy rt d t1 RNom rs
        le1 = bumpTyLe rt d t1 RNom rs rtle le RGNom r1
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = bumpTyLe rt d t2 RNom rs1 rtle le1 RGNom r2
     in bumpExprLe rt (Succ d) b rs2 rtle le2 rb
bumpExprLe rt d (ECoApp f _) rs rtle le (RECoApp rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (ECoAppR f _) rs rtle le (RECoAppR rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (ECast e _) rs rtle le (RECast re) = bumpExprLe rt d e rs rtle le re
bumpExprLe rt d (ECastR e rco) rs rtle le (RECastR re rrco) =
    bumpRCoLe rt d rco (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) rrco
bumpExprLe rt d (ESubMult e sc) rs rtle le (RESubMult re rsc) =
    bumpSubMultLe rt d sc (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) rsc
bumpExprLe rt d (EPack sc w e) rs rtle le (REPack rsc rw re) =
    let rs1 = bumpTy rt d sc RNom rs
        le1 = bumpTyLe rt d sc RNom rs rtle le RGNom rsc
        rs2 = bumpTy rt d w RNom rs1
        le2 = bumpTyLe rt d w RNom rs1 rtle le1 RGNom rw
     in bumpExprLe rt d e rs2 rtle le2 re
bumpExprLe rt d (EUnpack mp sc p _ b) rs rtle le (REUnpack rmp rsc rp rb) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d sc RNom rs1
        le2 = bumpTyLe rt d sc RNom rs1 rtle le1 RGNom rsc
        rs3 = bumpExpr rt d p rs2
        le3 = bumpExprLe rt d p rs2 rtle le2 rp
     in bumpExprLe rt (Succ (Succ d)) b rs3 rtle le3 rb
bumpExprLe rt d (EObservedField _ cur term) rs rtle le (REObservedField rcur rterm) =
    bumpExprLe rt d term (bumpExpr rt d cur rs) rtle (bumpExprLe rt d cur rs rtle le rcur) rterm
bumpExprLe rt d (EPrivateField sc orig cur) rs rtle le (REPrivateField rsc rorig rcur) =
    let rs1 = bumpTy rt d sc RNom rs
        le1 = bumpTyLe rt d sc RNom rs rtle le RGNom rsc
        rs2 = bumpExpr rt d orig rs1
        le2 = bumpExprLe rt d orig rs1 rtle le1 rorig
     in bumpExprLe rt d cur rs2 rtle le2 rcur
bumpExprLe rt d (EObservedCase sc p q r arms) rs rtle le (REObservedCase rsc rp rq rr ra) =
    let rs1 = bumpTy rt d sc RNom rs
        le1 = bumpTyLe rt d sc RNom rs rtle le RGNom rsc
        rs2 = bumpExpr rt d p rs1
        le2 = bumpExprLe rt d p rs1 rtle le1 rp
        rs3 = bumpExpr rt d q rs2
        le3 = bumpExprLe rt d q rs2 rtle le2 rq
        rs4 = bumpTy rt d r RNom rs3
        le4 = bumpTyLe rt d r RNom rs3 rtle le3 RGNom rr
     in bumpExprsLe rt (Succ (Succ d)) arms rs4 rtle le4 ra
bumpExprLe rt d (EUnpackNested sc p r arms) rs rtle le (REUnpackNested rsc rp rr ra) =
    let rs1 = bumpTy rt d sc RNom rs
        le1 = bumpTyLe rt d sc RNom rs rtle le RGNom rsc
        rs2 = bumpExpr rt d p rs1
        le2 = bumpExprLe rt d p rs1 rtle le1 rp
        rs3 = bumpTy rt d r RNom rs2
        le3 = bumpTyLe rt d r RNom rs2 rtle le2 RGNom rr
     in bumpExprsLe rt (Succ (Succ d)) arms rs3 rtle le3 ra
bumpExprLe rt d (EUnpackCase sc p r arms) rs rtle le (REUnpackCase rsc rp rr ra) =
    let rs1 = bumpTy rt d sc RNom rs
        le1 = bumpTyLe rt d sc RNom rs rtle le RGNom rsc
        rs2 = bumpExpr rt d p rs1
        le2 = bumpExprLe rt d p rs1 rtle le1 rp
        rs3 = bumpTy rt d r RNom rs2
        le3 = bumpTyLe rt d r RNom rs2 rtle le2 RGNom rr
     in bumpExprsLe rt (Succ d) arms rs3 rtle le3 ra
bumpExprLe rt d (EUnpackPack mp sc w e body) rs rtle le (REUnpackPack rmp rsc rw re rb) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d sc RNom rs1
        le2 = bumpTyLe rt d sc RNom rs1 rtle le1 RGNom rsc
        rs3 = bumpTy rt d w RNom rs2
        le3 = bumpTyLe rt d w RNom rs2 rtle le2 RGNom rw
        rs4 = bumpExpr rt d e rs3
        le4 = bumpExprLe rt d e rs3 rtle le3 re
     in bumpExprLe rt (Succ (Succ d)) body rs4 rtle le4 rb
bumpExprLe rt d (ECon _ _ ts _ xs _ es) rs rtle le (RECon rts rxs res) =
    let rs1 = bumpTys rt d ts RNom rs
        le1 = bumpTysLe rt d ts RNom rs rtle le RGNom rts
        rs2 = bumpTys rt d xs RNom rs1
        le2 = bumpTysLe rt d xs RNom rs1 rtle le1 RGNom rxs
     in bumpExprsLe rt d es rs2 rtle le2 res
bumpExprLe rt d (ECaseMatch e r m u) rs rtle le (RECaseMatch re rr rm ru) =
    let rs1 = bumpExpr rt d e rs
        le1 = bumpExprLe rt d e rs rtle le re
        rs2 = bumpTy rt d r RNom rs1
        le2 = bumpTyLe rt d r RNom rs1 rtle le1 RGNom rr
        rs3 = bumpExpr rt d m rs2
        le3 = bumpExprLe rt d m rs2 rtle le2 rm
     in bumpExprLe rt d u rs3 rtle le3 ru
bumpExprLe rt d (ECaseLit e r _ alts def) rs rtle le (RECaseLit re rr ralts rf) =
    let rs1 = bumpExpr rt d e rs
        le1 = bumpExprLe rt d e rs rtle le re
        rs2 = bumpTy rt d r RNom rs1
        le2 = bumpTyLe rt d r RNom rs1 rtle le1 RGNom rr
        rs3 = bumpExprs rt (Succ d) alts rs2
        le3 = bumpExprsLe rt (Succ d) alts rs2 rtle le2 ralts
     in bumpExprLe rt (Succ d) def rs3 rtle le3 rf
bumpExprLe rt d (ECase q e r alts) rs rtle le (RECase rq re rr ralts) =
    let rs1 = bumpTy rt d q RNom rs
        le1 = bumpTyLe rt d q RNom rs rtle le RGNom rq
        rs2 = bumpExpr rt d e rs1
        le2 = bumpExprLe rt d e rs1 rtle le1 re
        rs3 = bumpTy rt d r RNom rs2
        le3 = bumpTyLe rt d r RNom rs2 rtle le2 RGNom rr
     in bumpExprsLe rt d alts rs3 rtle le3 ralts
bumpExprLe rt d (ECaseR q i e _ r alts) rs rtle le (RECaseR rq ri re rr ralts) =
    let rs1 = bumpTy rt d q RNom rs
        le1 = bumpTyLe rt d q RNom rs rtle le RGNom rq
        rs2 = bumpTy rt d i RNom rs1
        le2 = bumpTyLe rt d i RNom rs1 rtle le1 RGNom ri
        rs3 = bumpExpr rt d e rs2
        le3 = bumpExprLe rt d e rs2 rtle le2 re
        rs4 = bumpTy rt d r RNom rs3
        le4 = bumpTyLe rt d r RNom rs3 rtle le3 RGNom rr
     in bumpExprsLe rt d alts rs4 rtle le4 ralts
bumpExprLe rt d (ELet mp ty a b) rs rtle le (RELet rmp rty ra rb) =
    let rs1 = bumpTy rt d mp RNom rs
        le1 = bumpTyLe rt d mp RNom rs rtle le RGNom rmp
        rs2 = bumpTy rt d ty RNom rs1
        le2 = bumpTyLe rt d ty RNom rs1 rtle le1 RGNom rty
        rs3 = bumpExpr rt d a rs2
        le3 = bumpExprLe rt d a rs2 rtle le2 ra
     in bumpExprLe rt (Succ d) b rs3 rtle le3 rb
bumpExprLe rt d (EFix a e) rs rtle le (REFix ra re) =
    bumpExprLe rt (Succ d) e (bumpTy rt d a RNom rs) rtle (bumpTyLe rt d a RNom rs rtle le RGNom ra) re
bumpExprLe rt d (ETy t) rs rtle le (RETy rt0) = bumpTyLe rt d t RNom rs rtle le RGNom rt0
bumpExprLe _ _ (ELit _) _ _ le RELit = le
bumpExprLe rt d (EAbsurd r _) rs rtle le (REAbsurd rr) = bumpTyLe rt d r RNom rs rtle le RGNom rr
bumpExprLe rt d (ESizeOrdLam p b) rs rtle le (RESizeOrdLam rp rb) =
    bumpExprLe rt (Succ d) b (bumpTy rt d p RNom rs) rtle (bumpTyLe rt d p RNom rs rtle le RGNom rp) rb
bumpExprLe rt d (ESizeSubLam a b0 b) rs rtle le (RESizeSubLam ra rb0 rb) =
    let rs1 = bumpTy rt d a RNom rs
        le1 = bumpTyLe rt d a RNom rs rtle le RGNom ra
        rs2 = bumpTy rt d b0 RNom rs1
        le2 = bumpTyLe rt d b0 RNom rs1 rtle le1 RGNom rb0
     in bumpExprLe rt (Succ d) b rs2 rtle le2 rb
bumpExprLe rt d (ESizeOrdApp f _) rs rtle le (RESizeOrdApp rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (ESizeSubApp f _) rs rtle le (RESizeSubApp rf) = bumpExprLe rt d f rs rtle le rf
bumpExprLe rt d (EDelay _ i f g) rs rtle le (REDelay ri rf rg) =
    let rs1 = bumpTy rt d i RNom rs
        le1 = bumpTyLe rt d i RNom rs rtle le RGNom ri
        rs2 = bumpTy rt d f RNom rs1
        le2 = bumpTyLe rt d f RNom rs1 rtle le1 RGNom rf
     in bumpExprLe rt d g rs2 rtle le2 rg
bumpExprLe rt d (EForce j _ e) rs rtle le (REForce rj re) =
    bumpTyLe rt d j RNom (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) RGNom rj
bumpExprLe rt d (ECoerceSize e sc) rs rtle le (RECoerceSize re rsc) =
    bumpSizeSubLe rt d sc (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) rsc
bumpExprLe rt d (ECloseCo tgt body) rs rtle le (RECloseCo rtgt rb) =
    bumpExprLe rt (Succ d) body (bumpCloseCo rt d tgt rs) rtle (bumpCloseCoLe rt d tgt rs rtle le rtgt) rb

-- | 'bumpExprs' stays below any sound role table.
bumpExprsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleExprs rt' (prependNom d rs') es ->
    RolesLe (bumpExprs rt d es rs) rs'
bumpExprsLe _ _ [] _ _ le REsNil = le
bumpExprsLe rt d (e : es) rs rtle le (REsCons re rest) =
    bumpExprsLe rt d es (bumpExpr rt d e rs) rtle (bumpExprLe rt d e rs rtle le re) rest

-- | 'bumpKinds' stays below any sound role table.
bumpKindsLe ::
    foreach (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (rsRev :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RolesLe rsRev rsRev' ->
    RoleKinds rt' rs' ks rsRev' ->
    RolesLe (bumpKinds rt ks rs rsRev) (revAppendRoles rs' rsRev')
bumpKindsLe _ [] [] _ _ ListLENil leRev RKNil = leRev
bumpKindsLe _ [] (_ : _) _ _ (ListLECons _ _) _ rk = case rk of {}
bumpKindsLe _ (_ : _) [] _ _ ListLENil _ rk = case rk of {}
bumpKindsLe rt (k : ks) (r : rs) rsRev rtle (ListLECons leHead leTail) leRev (RKCons rk rest) =
    let le1 = bumpKindLe rt Zero k rsRev rtle leRev rk
     in bumpKindsLe rt ks rs (r : bumpKind rt Zero k rsRev) rtle leTail (ListLECons leHead le1) rest

-- | Two successive type updates stay below the same sound role table.
bumpTyPairLe ::
    foreach (rt :: RoleTable) (d :: Nat) (l :: Ty) (r :: Ty) (reqL :: Role) (reqR :: Role) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleTy rt' (prependNom d rs') l reqL ->
    RoleTy rt' (prependNom d rs') r reqR ->
    RolesLe (bumpTy rt d r reqR (bumpTy rt d l reqL rs)) rs'
bumpTyPairLe rt d l r reqL reqR rs rtle le rl rr =
    let le1 = bumpTyLe rt d l reqL rs rtle le (roleGeRefl reqL) rl
        rs1 = bumpTy rt d l reqL rs
     in bumpTyLe rt d r reqR rs1 rtle le1 (roleGeRefl reqR) rr

-- | Obtain the updated role bound and the tail evidence for an equality slot.
{-# NOINLINE bumpEqSlotLe #-}
bumpEqSlotLe ::
    foreach (rt :: RoleTable) (d :: Nat) (k1 :: Kind) (k2 :: Kind) (l :: Ty) (r :: Ty) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleSlots rt' (prependNom d rs') (SEq k1 k2 (MkEqn l r) : slots) ->
    Tuple2
        (RolesLe (bumpTy rt d r RNom (bumpTy rt d l RNom (bumpKind rt d k2 (bumpKind rt d k1 rs)))) rs')
        (RoleSlots rt' (RNom : prependNom d rs') slots)
bumpEqSlotLe rt d k1 k2 l r rs rtle le (RSEq rk1 rk2 rl rr rest) =
    let le1 = bumpKindLe rt d k1 rs rtle le rk1
        rs1 = bumpKind rt d k1 rs
        le2 = bumpKindLe rt d k2 rs1 rtle le1 rk2
        rs2 = bumpKind rt d k2 rs1
     in (bumpTyPairLe rt d l r RNom RNom rs2 rtle le2 rl rr, rest)

-- | Obtain the updated role bound and the tail evidence for a field slot.
{-# NOINLINE bumpFieldSlotLe #-}
bumpFieldSlotLe ::
    foreach (rt :: RoleTable) (d :: Nat) (mp :: Ty) (f :: Ty) (slots :: List Slot) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleSlots rt' (prependNom d rs') (SField mp f : slots) ->
    Tuple2
        (RolesLe (bumpTy rt d f (fieldSlotRole slots) (bumpTy rt d mp RNom rs)) rs')
        (RoleSlots rt' (RNom : prependNom d rs') slots)
bumpFieldSlotLe rt d mp f slots rs rtle le (RSField rmp rf rest) =
    (bumpTyPairLe rt d mp f RNom (fieldSlotRole slots) rs rtle le rmp rf, rest)

-- | 'bumpSlots' stays below any sound role table.
bumpSlotsLe ::
    foreach (rt :: RoleTable) (d :: Nat) (slots :: List Slot) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleSlots rt' (prependNom d rs') slots ->
    RolesLe (bumpSlots rt d slots rs) rs'
bumpSlotsLe _ _ [] _ _ le RSNil = le
bumpSlotsLe rt d (SEx k : slots) rs rtle le (RSEx rk rest) =
    bumpSlotsLe rt (Succ d) slots (bumpKind rt d k rs) rtle (bumpKindLe rt d k rs rtle le rk) rest
bumpSlotsLe rt d (SEq k1 k2 (MkEqn l r) : slots) rs rtle le rslots =
    case bumpEqSlotLe rt d k1 k2 l r rs rtle le rslots of
        (le1, rest) ->
            let rs1 = bumpKind rt d k2 (bumpKind rt d k1 rs)
             in bumpSlotsLe rt (Succ d) slots (bumpTy rt d r RNom (bumpTy rt d l RNom rs1)) rtle le1 rest
bumpSlotsLe rt d (SEqR (MkEqn l r) : slots) rs rtle le (RSEqR rl rr rest) =
    let le1 = bumpTyPairLe rt d l r RRep RRep rs rtle le rl rr
     in bumpSlotsLe rt d slots (bumpTy rt d r RRep (bumpTy rt d l RRep rs)) rtle le1 rest
bumpSlotsLe rt d (SPrimField _ : slots) rs rtle le (RSPrim rest) = bumpSlotsLe rt d slots rs rtle le rest
bumpSlotsLe rt d (SSizeOrd _ _ l r : slots) rs rtle le (RSSizeOrd rl rr rest) =
    let le1 = bumpTyPairLe rt d l r RNom RNom rs rtle le rl rr
     in bumpSlotsLe rt d slots (bumpTy rt d r RNom (bumpTy rt d l RNom rs)) rtle le1 rest
bumpSlotsLe rt d (SField mp f : slots) rs rtle le rslots =
    case bumpFieldSlotLe rt d mp f slots rs rtle le rslots of
        (le1, rest) ->
            let rs1 = bumpTy rt d f (fieldSlotRole slots) (bumpTy rt d mp RNom rs)
             in bumpSlotsLe rt (Succ d) slots rs1 rtle le1 rest

-- | 'bumpCons' stays below any sound role table.
bumpConsLe ::
    foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) ->
    RoleTableLe rt rt' ->
    RolesLe rs rs' ->
    RoleCons rt' rs' cs ->
    RolesLe (bumpCons rt cs rs) rs'
bumpConsLe _ [] _ _ le RCNil = le
bumpConsLe rt (MkCon slots : cs) rs rtle le (RCCons rslots rest) =
    bumpConsLe rt cs (bumpSlots rt Zero slots rs) rtle (bumpSlotsLe rt Zero slots rs rtle le rslots) rest

-- | 'stepDecls' stays below any sound role table.
stepDeclsLe ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    RoleTableLe rt rt' ->
    RoleTableLe rts rts' ->
    RolesOk sig rt' ds rts' ->
    RoleTableLe (stepDecls rt ds rts) rts'
stepDeclsLe _ [] [] _ ListLENil RolesNil = ListLENil
stepDeclsLe _ [] (_ : _) _ (ListLECons _ _) ok = case ok of {}
stepDeclsLe rt (MkDecl ks cs : ds) (rs : rts) rtle (ListLECons le restLe) (RolesDecl rk rcs restOk) =
    let le1 = bumpKindsLe rt ks rs [] rtle le ListLENil rk
        le2 = bumpConsLe rt cs (bumpKinds rt ks rs []) rtle le1 rcs
     in case revRolesInvolR le of
            Refl -> ListLECons (revRolesLe le2) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe rt (MkCoDecl ks cs : ds) (rs : rts) rtle (ListLECons le restLe) (RolesCoDecl rk rcs restOk) =
    let le1 = bumpKindsLe rt ks rs [] rtle le ListLENil rk
        le2 = bumpConsLe rt cs (bumpKinds rt ks rs []) rtle le1 rcs
     in case revRolesInvolR le of
            Refl -> ListLECons (revRolesLe le2) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe rt (MkFamilyDecl ks _ _ : ds) (_ : rts) rtle (ListLECons _ restLe) (RolesFamily ok) = ListLECons (rolesLeRefl (nominalParams ks)) (stepDeclsLe rt ds rts rtle restLe ok)
stepDeclsLe rt (MkIdxFamilyDecl ks _ _ _ : ds) (_ : rts) rtle (ListLECons _ restLe) (RolesIdxFamily ok) = ListLECons (rolesLeRefl (nominalParams ks)) (stepDeclsLe rt ds rts rtle restLe ok)
stepDeclsLe rt (MkNewDecl ks rep : ds) (rs : rts) rtle (ListLECons le restLe) (RolesNew rk rrep restOk) =
    let le1 = bumpKindsLe rt ks rs [] rtle le ListLENil rk
        le2 = bumpTyLe rt Zero rep RRep (bumpKinds rt ks rs []) rtle le1 RGRep rrep
     in case revRolesInvolR le of
            Refl -> ListLECons (revRolesLe le2) (stepDeclsLe rt ds rts rtle restLe restOk)
stepDeclsLe _ (_ : _) [] _ ListLENil ok = case ok of {}

-- | Same-length witness between a typing context and a role list.
type CtxLen :: List Entry -> List Role -> Type
data CtxLen g rs where
    CLNil :: CtxLen [] []
    CLCons :: CtxLen g rs -> CtxLen (en : g) (r : rs)

-- | 'paramCtxAcc' has the length of 'revAppendRoles'.
paramCtxAccLen ::
    forall ps acc.
    foreach (ks :: List Kind) (rs :: List Role) ->
    CtxLen ps acc ->
    RoleLen ks rs ->
    CtxLen (paramCtxAcc ps ks) (revAppendRoles rs acc)
paramCtxAccLen [] [] cl RLNil = cl
paramCtxAccLen (k : ks) (r : rs) cl (RLCons rl) =
    paramCtxAccLen @(EType k : ps) @(r : acc) ks rs (CLCons cl) rl

-- | 'paramCtx' has the length of 'revRoles'.
paramCtxLen :: foreach (ks :: List Kind) (rs :: List Role) -> RoleLen ks rs -> CtxLen (paramCtx ks) (revRoles rs)
paramCtxLen ks rs rl = paramCtxAccLen ks rs CLNil rl

-- | A role lookup satisfying a demand.
type ExRoleGe :: List Role -> Nat -> Role -> Type
data ExRoleGe rs x req where
    ExRoleGe :: Lookup rs x r -> RoleGe r req -> ExRoleGe rs x req

-- | Lookup at a bumped variable satisfies its demand at a fixed point.
lookupBumpVar ::
    foreach (d :: Nat) (x :: Nat) (req :: Role) (rs :: List Role) ->
    CtxLen g (prependNom d rsFin) ->
    LookupEntry g x en ->
    RolesLe (bumpVar d x req rs) rsFin ->
    ExRoleGe (prependNom d rsFin) x req
lookupBumpVar (Succ _) Zero _ _ (CLCons _) EHere _ = ExRoleGe LHere RGNom
lookupBumpVar (Succ d) (Succ x) req rs (CLCons cl) (EThere l) le =
    case lookupBumpVar d x req rs cl l le of
        ExRoleGe l' g -> ExRoleGe (LThere l') g
lookupBumpVar Zero p req rs cl l le = lookupBumpAt p req rs cl l le

-- | 'lookupBumpVar' at depth 0.
lookupBumpAt ::
    foreach (p :: Nat) (req :: Role) (rs :: List Role) ->
    CtxLen g rsFin ->
    LookupEntry g p en ->
    RolesLe (bumpAt p req rs) rsFin ->
    ExRoleGe rsFin p req
lookupBumpAt p req rs cl l le = case rs of
    [] -> case le of
        ListLENil -> case cl of
            CLNil -> case l of {}
    r : rs' -> case p of
        Zero -> case le of
            ListLECons (MkRoleLe g) _ -> case cl of
                CLCons _ -> case l of
                    EHere -> ExRoleGe LHere (roleGeTrans g (maxRoleGeR r req))
        Succ p' -> case le of
            ListLECons _ le' -> case cl of
                CLCons cl' -> case l of
                    EThere l' -> case lookupBumpAt p' req rs' cl' l' le' of
                        ExRoleGe lr g -> ExRoleGe (LThere lr) g

-- | 'relCtx' keeps context length.
ctxLenRel :: CtxLen g rs -> CtxLen (relCtx g) rs
ctxLenRel CLNil = CLNil
ctxLenRel (CLCons cl) = CLCons (ctxLenRel cl)

-- | Soundness of 'bumpTy' at a fixed point.
bumpTyOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g t k ->
    RolesLe (bumpTy rt d t req rs) rsFin ->
    RoleTy rt (prependNom d rsFin) t req
bumpTyOk _ _ _ RPhant _ _ _ _ _ = RTPhant
bumpTyOk rt d t RRep rs sh cl hk le = bumpTyActOk rt d t RRep rs sh cl hk le
bumpTyOk rt d t RNom rs sh cl hk le = bumpTyActOk rt d t RNom rs sh cl hk le

-- | Soundness of 'bumpKind' at a fixed point.
bumpKindOk ::
    foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    WfKind sig g k ->
    RolesLe (bumpKind rt d k rs) rsFin ->
    RoleKind rt (prependNom d rsFin) k
bumpKindOk rt d (KTy KClassSort !h) rs sh cl (WfKTypeHead hr) le =
    RKTySort (bumpTyOk rt d h RNom rs sh cl (KTypeHead hr) le)
bumpKindOk rt d (KTy (KClassVal !h) a) rs sh cl (WfKTy hr ha) le =
    let rs1 = bumpTy rt d h RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d a RNom rs1) le
     in RKTyVal (bumpTyOk rt d h RNom rs sh cl (KTypeHead hr) le1) (bumpTyOk rt d a RNom rs1 sh cl ha le)
bumpKindOk rt d (KFun m k1 k2) rs sh cl (WfKFun km wk1 wk2 _) le =
    let rs1 = bumpKind rt d k1 rs
        rs2 = bumpKind rt (Succ d) k2 rs1
        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le
        le1 = rolesLeTrans (bumpKindMono rt (Succ d) k2 rs1) le2
     in RKFun
            (bumpTyOk rt d m RNom rs2 sh cl km le)
            (bumpKindOk rt d k1 rs sh cl wk1 le1)
            (bumpKindOk rt (Succ d) k2 rs1 sh (CLCons cl) wk2 le2)
bumpKindOk rt d (KCoFun t1 t2 k) rs sh cl (WfKCoFun h1 h2 wk _) le =
    let rs1 = bumpTy rt d t1 RNom rs
        rs2 = bumpTy rt d t2 RNom rs1
        le2 = rolesLeTrans (bumpKindMono rt (Succ d) k rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
     in RKCoFun
            (bumpTyOk rt d t1 RNom rs sh cl h1 le1)
            (bumpTyOk rt d t2 RNom rs1 sh cl h2 le2)
            (bumpKindOk rt (Succ d) k rs2 sh (CLCons cl) wk le)

-- | Soundness of 'bumpKind' for well-formed result kinds at a fixed point.
bumpResultKindOk ::
    foreach (rt :: RoleTable) (d :: Nat) (k :: Kind) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    WfResultKind sig g k ->
    RolesLe (bumpKind rt d k rs) rsFin ->
    RoleKind rt (prependNom d rsFin) k
bumpResultKindOk rt d k rs sh cl (WRKBind wk) le = bumpKindOk rt d k rs sh cl wk le
bumpResultKindOk _ _ (KTy KClassSort TSort) _ _ _ WRKSort _ = RKTySort RTSort

-- | A prefix of 'RoleArgs' tracking the remaining declared roles @drsRest@.
type RoleArgsTo :: RoleTable -> List Role -> List Ty -> List Role -> List Role -> Role -> Type
data RoleArgsTo rt rs us drs drsRest req where
    RATNil :: RoleArgsTo rt rs [] drs drs req
    RATCons ::
        RoleTy rt rs u (composeRole req r) ->
        RoleArgsTo rt rs us drs drsRest req ->
        RoleArgsTo rt rs (u : us) (r : drs) drsRest req

-- | Snoc one checked argument onto a prefix 'RoleArgsTo'.
roleArgsToSnoc ::
    RoleArgsTo rt rs us drs (r : drsRest) req ->
    RoleTy rt rs u (composeRole req r) ->
    RoleArgsTo rt rs (appendTys us [u]) drs drsRest req
roleArgsToSnoc RATNil ru = RATCons ru RATNil
roleArgsToSnoc (RATCons r0 rest) ru = RATCons r0 (roleArgsToSnoc rest ru)

-- | Forget the remaining declared roles of 'RoleArgsTo'.
roleArgsFromTo :: RoleArgsTo rt rs us drs drsRest req -> RoleArgs rt rs us drs req
roleArgsFromTo RATNil = RANil
roleArgsFromTo (RATCons r rest) = RACons r (roleArgsFromTo rest)

-- | Result of checking a curried spine at a fixed point.
type BumpAppRes :: RoleTable -> List Role -> Ty -> Role -> Maybe (List Role) -> Type
data BumpAppRes rt rsFin t req mdrs where
    BARPlain :: RoleTy rt rsFin t req -> BumpAppRes rt rsFin t req Nothing
    BAROver :: RoleTy rt rsFin t req -> BumpAppRes rt rsFin t req (Just [])
    BARCon ::
        Is2 dc us ->
        Lookup rt dc drs ->
        RoleArgsTo rt rsFin us drs drsRest req ->
        t :~: tConApp dc us ->
        BumpAppRes rt rsFin t req (Just drsRest)

-- | Extract 'RoleTy' from a 'BumpAppRes'.
barToRoleTy :: BumpAppRes rt rsFin t req mdrs -> RoleTy rt rsFin t req
barToRoleTy (BARPlain r) = r
barToRoleTy (BAROver r) = r
barToRoleTy (BARCon _ l rat Refl) = RTDApp l (roleArgsFromTo rat)

-- | Extend an application with no declared argument roles.
extendPlain ::
    BumpAppRes rt rs f req Nothing ->
    RoleTy rt rs a (composeRole req RNom) ->
    BumpAppRes rt rs (TApp f a) req Nothing
extendPlain (BARPlain rf) ra = BARPlain (RTApp rf ra)

-- | Consume the next declared role and retain the constructor spine.
extendCon ::
    foreach (a :: Ty) ->
    BumpAppRes rt rs f req (Just (r : rest)) ->
    RoleTy rt rs a (composeRole req r) ->
    BumpAppRes rt rs (TApp f a) req (Just rest)
extendCon a (BARCon (Is2 dc us) l rat Refl) ra = case applyTyArgsAppend (TCon dc) us [a] of
    Refl -> BARCon (Is2 dc (appendTys us [a])) l (roleArgsToSnoc rat ra) Refl

-- | Extract the remaining declared-role tag of a 'BumpSpineRes'.
bumpSpineTag :: BumpSpineRes -> Maybe (List Role)
bumpSpineTag (MkBumpSpine mdrs _) = mdrs

-- | Check one spine step at a fixed point.
bumpAppStepOk ::
    foreach (rt :: RoleTable) (d :: Nat) (f :: Ty) (a :: Ty) (req :: Role) (rs :: List Role) (res :: BumpSpineRes) ->
    bumpApp rt d f req rs :~: res ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g f kf ->
    HasKind sig g a ka ->
    RolesLe (bumpSpineRoles (bumpAppStep rt d a req res)) rsFin ->
    BumpAppRes rt (prependNom d rsFin) (TApp f a) req (bumpSpineTag (bumpAppStep rt d a req res))
bumpAppStepOk rt d f a req rs (MkBumpSpine (Just (r : _)) rs1) eq sh cl hf ha le =
    let leF = rolesLeTrans (bumpTyMono rt d a (composeRole req r) rs1) le
        ra = bumpTyOk rt d a (composeRole req r) rs1 sh cl ha le
     in case eq of
            Refl -> extendCon a (bumpAppOk rt d f req rs sh cl hf leF) ra
bumpAppStepOk rt d f a req rs (MkBumpSpine (Just []) rs1) eq sh cl hf ha le =
    let leF = rolesLeTrans (bumpTyMono rt d a (composeRole req RNom) rs1) le
        ra = bumpTyOk rt d a (composeRole req RNom) rs1 sh cl ha le
     in case eq of
            Refl -> BAROver (RTApp (barToRoleTy (bumpAppOk rt d f req rs sh cl hf leF)) ra)
bumpAppStepOk rt d f a req rs (MkBumpSpine Nothing rs1) eq sh cl hf ha le =
    let leF = rolesLeTrans (bumpTyMono rt d a (composeRole req RNom) rs1) le
        ra = bumpTyOk rt d a (composeRole req RNom) rs1 sh cl ha le
     in case eq of
            Refl -> extendPlain (bumpAppOk rt d f req rs sh cl hf leF) ra

-- | Demand the syntax tag before the indexed derivation.
{-# NOINLINE forceTyTag #-}
forceTyTag :: Ty -> a -> a
forceTyTag !_ proof = proof

-- | Soundness of 'bumpApp' at a fixed point.
bumpAppOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g t k ->
    RolesLe (bumpSpineRoles (bumpApp rt d t req rs)) rsFin ->
    BumpAppRes rt (prependNom d rsFin) t req (bumpSpineTag (bumpApp rt d t req rs))
bumpAppOk rt d subject req rs sh cl proof le =
    forceTyTag
        subject
        ( case proof of
            KVarT l _ -> case subject of
                TVar x -> case lookupBumpVar d x req rs cl l le of
                    ExRoleGe lr g -> BARPlain (RTVar lr g)
            KVarTR l _ -> case subject of
                TVar x -> case lookupBumpVar d x req rs cl l le of
                    ExRoleGe lr g -> BARPlain (RTVar lr g)
            KVarR l _ -> case subject of
                TVar x -> case lookupBumpVar d x req rs cl l le of
                    ExRoleGe lr g -> BARPlain (RTVar lr g)
            KVarO l _ -> case subject of
                TVar x -> case lookupBumpVar d x req rs cl l le of
                    ExRoleGe lr g -> BARPlain (RTVar lr g)
            KTypeHead hr -> case subject of
                TTypeHead _ r ->
                    BARPlain (RTTypeHead (bumpTyOk rt d r RNom rs sh cl hr le))
            KLevity -> case subject of
                TLevity -> BARPlain RTLevity
            KLevVal -> case subject of
                TLevVal _ -> BARPlain RTLevVal
            KRuntimeRep -> case subject of
                TRuntimeRep -> BARPlain RTRuntimeRep
            KRepBoxed hl -> case subject of
                TRepBoxed l ->
                    BARPlain (RTRepBoxed (bumpTyOk rt d l RNom rs sh cl hl le))
            KRepScalar -> case subject of
                TRepScalar _ -> BARPlain RTRepScalar
            KRepTuple hreps -> case subject of
                TRepTuple reps ->
                    BARPlain (RTRepTuple (bumpKRepTysOk rt d reps RNom rs sh cl hreps le))
            KRepSum hreps -> case subject of
                TRepSum reps ->
                    BARPlain (RTRepSum (bumpKRepTysOk rt d reps RNom rs sh cl hreps le))
            KStatePrim hs -> case subject of
                TStatePrim s ->
                    BARPlain (RTStatePrim (bumpTyOk rt d s RNom rs sh cl hs le))
            KUTuple hts -> case subject of
                TUnboxedTuple reps ts ->
                    let rs1 = bumpTys rt d reps RNom rs
                        le1 = rolesLeTrans (bumpTysMono rt d ts req rs1) le
                     in BARPlain
                            ( RTUTuple
                                (bumpKUTupleRepsOk rt d reps RNom rs sh cl hts le1)
                                (bumpKUTupleTysOk rt d ts req rs1 sh cl hts le)
                            )
            KUSum hts -> case subject of
                TUnboxedSum reps ts ->
                    let rs1 = bumpTys rt d reps RNom rs
                        le1 = rolesLeTrans (bumpTysMono rt d ts req rs1) le
                     in BARPlain
                            ( RTUSum
                                (bumpKUTupleRepsOk rt d reps RNom rs sh cl hts le1)
                                (bumpKUTupleTysOk rt d ts req rs1 sh cl hts le)
                            )
            KArr km kmp kr1 kr2 ha hb -> case subject of
                TArr _ m mp h1 h2 a b ->
                    let rs1 = bumpTy rt d a req rs
                        rs2 = bumpTy rt d b req rs1
                        rs3 = bumpTy rt d m RNom rs2
                        rs4 = bumpTy rt d mp RNom rs3
                        rs5 = bumpTy rt d h1 RNom rs4
                        le5 = rolesLeTrans (bumpTyMono rt d h2 RNom rs5) le
                        le4 = rolesLeTrans (bumpTyMono rt d h1 RNom rs4) le5
                        le3 = rolesLeTrans (bumpTyMono rt d mp RNom rs3) le4
                        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d b req rs1) le2
                     in BARPlain
                            ( RTArr
                                (bumpTyOk rt d m RNom rs2 sh cl km le3)
                                (bumpTyOk rt d mp RNom rs3 sh cl kmp le4)
                                (bumpTyOk rt d h1 RNom rs4 sh cl (KTypeHead kr1) le5)
                                (bumpTyOk rt d h2 RNom rs5 sh cl (KTypeHead kr2) le)
                                (bumpTyOk rt d a req rs sh cl ha le1)
                                (bumpTyOk rt d b req rs1 sh cl hb le2)
                            )
            KAll km wk hb -> case subject of
                TAll _ m k b ->
                    let rs1 = bumpKind rt d k rs
                        rs2 = bumpTy rt (Succ d) b req rs1
                        le2 = rolesLeTrans (bumpTyMono rt d m RNom rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le2
                     in BARPlain
                            ( RTAll
                                (bumpTyOk rt d m RNom rs2 sh cl km le)
                                (bumpKindOk rt d k rs sh cl wk le1)
                                (bumpTyOk rt (Succ d) b req rs1 sh (CLCons cl) hb le2)
                            )
            KExists wk hb -> case subject of
                TExists _ k b ->
                    let rs1 = bumpKind rt d k rs
                        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le
                     in BARPlain
                            ( RTExists
                                (bumpKindOk rt d k rs sh cl wk le1)
                                (bumpTyOk rt (Succ d) b req rs1 sh (CLCons cl) hb le)
                            )
            KPi _ kmp ha hb -> case subject of
                TPi _ _ mp a b ->
                    let rs1 = bumpTy rt d a RNom rs
                        rs2 = bumpTy rt (Succ d) b req rs1
                        le2 = rolesLeTrans (bumpTyMono rt d mp RNom rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs1) le2
                     in BARPlain
                            ( RTPi
                                (bumpTyOk rt d mp RNom rs2 sh cl kmp le)
                                (bumpTyOk rt d a RNom rs sh cl ha le1)
                                (bumpTyOk rt (Succ d) b req rs1 sh (CLCons cl) hb le2)
                            )
            KCoArr wrk1 wrk2 h1 h2 hb -> case subject of
                TCoArr k1 k2 t1 t2 b ->
                    let rs1 = bumpKind rt d k1 rs
                        rs2 = bumpKind rt d k2 rs1
                        rs3 = bumpTy rt d t1 RNom rs2
                        rs4 = bumpTy rt d t2 RNom rs3
                        le4 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs4) le
                        le3 = rolesLeTrans (bumpTyMono rt d t2 RNom rs3) le4
                        le2 = rolesLeTrans (bumpTyMono rt d t1 RNom rs2) le3
                        le1 = rolesLeTrans (bumpKindMono rt d k2 rs1) le2
                     in BARPlain
                            ( RTCoArr
                                (bumpResultKindOk rt d k1 rs sh cl wrk1 le1)
                                (bumpResultKindOk rt d k2 rs1 sh cl wrk2 le2)
                                (bumpTyOk rt d t1 RNom rs2 sh cl h1 le3)
                                (bumpTyOk rt d t2 RNom rs3 sh cl h2 le4)
                                (bumpTyOk rt (Succ d) b req rs4 sh (CLCons cl) hb le)
                            )
            KCoArrR h1 h2 hb -> case subject of
                TCoArrR t1 t2 b ->
                    let rs1 = bumpTy rt d t1 req rs
                        rs2 = bumpTy rt d t2 req rs1
                        le2 = rolesLeTrans (bumpTyMono rt (Succ d) b req rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d t2 req rs1) le2
                     in BARPlain
                            ( RTCoArrR
                                (bumpTyOk rt d t1 req rs sh cl h1 le1)
                                (bumpTyOk rt d t2 req rs1 sh cl h2 le2)
                                (bumpTyOk rt (Succ d) b req rs2 sh (CLCons cl) hb le)
                            )
            KMatchability -> case subject of
                TMatchability -> BARPlain RTMatchability
            KMultiplicity -> case subject of
                TMultiplicity -> BARPlain RTMultiplicity
            KMultOne -> case subject of
                TMultOne -> BARPlain RTMultOne
            KMultMany -> case subject of
                TMultMany -> BARPlain RTMultMany
            KMultMul hp hq -> case subject of
                TMultMul p q ->
                    let rs1 = bumpTy rt d p RNom rs
                        le1 = rolesLeTrans (bumpTyMono rt d q RNom rs1) le
                     in BARPlain (RTMultMul (bumpTyOk rt d p RNom rs sh cl hp le1) (bumpTyOk rt d q RNom rs1 sh cl hq le))
            KSize -> case subject of
                TSize -> BARPlain RTSize
            KExtSize -> case subject of
                TExtSize -> BARPlain RTExtSize
            KSize0 -> case subject of
                TSize0 -> BARPlain RTSize0
            KSizeUp hi -> case subject of
                TSizeUp i ->
                    BARPlain (RTSizeUp (bumpTyOk rt d i RNom rs sh cl hi le))
            KSizeMax hi hj -> case subject of
                TSizeMax i j ->
                    let rs1 = bumpTy rt d i RNom rs
                        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
                     in BARPlain (RTSizeMax (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d j RNom rs1 sh cl hj le))
            KSizeFin hi -> case subject of
                TSizeFin i ->
                    BARPlain (RTSizeFin (bumpTyOk rt d i RNom rs sh cl hi le))
            KSizeInfty -> case subject of
                TSizeInfty -> BARPlain RTSizeInfty
            KSizeLt hi hj -> case subject of
                TSizeLt _ i j ->
                    let rs1 = bumpTy rt d i RNom rs
                        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
                     in BARPlain (RTSizeLt (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d j RNom rs1 sh cl hj le))
            KSizeLe hi hj -> case subject of
                TSizeLe _ i j ->
                    let rs1 = bumpTy rt d i RNom rs
                        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
                     in BARPlain (RTSizeLe (bumpTyOk rt d i RNom rs sh cl hi le1) (bumpTyOk rt d j RNom rs1 sh cl hj le))
            KSizeSub ha hb -> case subject of
                TSizeSub a b ->
                    let rs1 = bumpTy rt d a RNom rs
                        le1 = rolesLeTrans (bumpTyMono rt d b RNom rs1) le
                     in BARPlain (RTSizeSub (bumpTyOk rt d a RNom rs sh cl ha le1) (bumpTyOk rt d b RNom rs1 sh cl hb le))
            KDelayed hmf hi hf -> case subject of
                TDelayed _ mf i f ->
                    let rs1 = bumpTy rt d mf RNom rs
                        rs2 = bumpTy rt d i RNom rs1
                        le2 = rolesLeTrans (bumpTyMono rt d f RNom rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d i RNom rs1) le2
                     in BARPlain
                            ( RTDelayed
                                (bumpTyOk rt d mf RNom rs sh cl hmf le1)
                                (bumpTyOk rt d i RNom rs1 sh cl hi le2)
                                (bumpTyOk rt d f RNom rs2 sh cl hf le)
                            )
            KSizeArr hp hb -> case subject of
                TSizeArr p b ->
                    let rs1 = bumpTy rt d p RNom rs
                        le1 = rolesLeTrans (bumpTyMono rt d b req rs1) le
                     in BARPlain (RTSizeArr (bumpTyOk rt d p RNom rs sh cl hp le1) (bumpTyOk rt d b req rs1 sh cl hb le))
            KSolo ka -> case subject of
                TSolo a ->
                    BARPlain (RTSolo (bumpTyOk rt d a req rs sh cl ka le))
            KPrim -> case subject of
                TPrim _ -> BARPlain RTPrim
            KCon ld -> case subject of
                TCon dc -> case shapeLookupAny sh ld of
                    ShapeLookup lr _ -> case rolesOfLookup rt lr of
                        Refl -> BARCon (Is2 dc []) lr RATNil Refl
            KApp hf ha _ -> case subject of
                TApp f a ->
                    bumpAppStepOk rt d f a req rs (bumpApp rt d f req rs) Refl sh cl hf ha le
            KCApp hf _ _ -> case subject of
                TCApp f _ ->
                    BARPlain (RTCApp (bumpTyOk rt d f req rs sh cl hf le))
            KCast _ ht _ -> case subject of
                TCast t _ ->
                    BARPlain (RTCast (bumpTyOk rt d t req rs sh cl ht le))
            KFamily _ ka -> case subject of
                TFam _ args -> BARPlain (RTFamily (bumpKArgsTysOk rt d args RNom rs sh cl ka le))
            KIdxFamily _ ka _ -> case subject of
                TFam _ args -> BARPlain (RTFamily (bumpKArgsTysOk rt d args RNom rs sh cl ka le))
            KPro _ kts _ _ kfields -> case subject of
                TPro _ _ ts fs ->
                    let rs1 = bumpTys rt d ts RNom rs
                        le1 = rolesLeTrans (bumpTysMono rt d fs RNom rs1) le
                     in BARPlain
                            ( RTPro
                                (bumpKArgsTysOk rt d ts RNom rs sh cl kts le1)
                                (bumpTysOk rt d fs RNom rs1 sh cl kfields le)
                            )
            KHidden _ he -> case subject of
                THidden e -> BARPlain (RTHidden (bumpExprOk rt d e rs sh (ctxLenRel cl) he le))
            KTm he _ _ -> case subject of
                TTm e ->
                    BARPlain (RTTm (bumpExprOk rt d e rs sh (ctxLenRel cl) he le))
        )

-- | Soundness of 'bumpTyAct' at a fixed point.
bumpTyActOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKind sig g t k ->
    RolesLe (bumpTyAct rt d t req rs) rsFin ->
    RoleTy rt (prependNom d rsFin) t req
bumpTyActOk rt d t req rs sh cl hk le = barToRoleTy (bumpAppOk rt d t req rs sh cl hk le)

-- | Soundness of 'bumpTys' on 'KArgs' at a fixed point.
bumpKArgsTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KArgs sig g us ks env ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) us req
bumpKArgsTysOk _ _ [] _ _ _ _ KArgsNil _ = RTysNil
bumpKArgsTysOk rt d (u : us) req rs sh cl (KArgsCons hu hus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh cl hu le1)
            (bumpKArgsTysOk rt d us req rs1 sh cl hus le)

-- | Soundness of 'bumpTys' at a fixed point.
bumpTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KFields sig g us fs env ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) us req
bumpTysOk _ _ [] _ _ _ _ KFieldsNil _ = RTysNil
bumpTysOk rt d (u : us) req rs sh cl (KFieldsCons _ hu hus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh cl hu le1)
            (bumpTysOk rt d us req rs1 sh cl hus le)

-- | List of kinding derivations for a list of types.
type HasKindList :: Sig -> List Entry -> List Ty -> Type
data HasKindList sig g ts where
    HKLNil :: HasKindList sig g []
    HKLCons :: HasKind sig g t k -> HasKindList sig g ts -> HasKindList sig g (t : ts)

-- | Result of peeling 'applyTyArgs' off a kinding derivation.
type ApplyKindSplit :: Sig -> List Entry -> Ty -> List Ty -> Type
data ApplyKindSplit sig g f ts where
    ApplyKindSplit :: HasKind sig g f kf -> HasKindList sig g ts -> ApplyKindSplit sig g f ts

-- | Remove one application from the head and prepend its argument evidence.
{-# NOINLINE peelApplyKind #-}
peelApplyKind :: ApplyKindSplit sig g (TApp f t) ts -> ApplyKindSplit sig g f (t : ts)
peelApplyKind (ApplyKindSplit (KApp hf ht _) hls) = ApplyKindSplit hf (HKLCons ht hls)

-- | Split @HasKind (applyTyArgs f ts)@ by a retained head and type list.
splitApplyKindsByTys ::
    forall sig g k.
    foreach (f :: Ty) (ts :: List Ty) ->
    HasKind sig g (applyTyArgs f ts) k ->
    ApplyKindSplit sig g f ts
splitApplyKindsByTys _ [] hk = ApplyKindSplit hk HKLNil
splitApplyKindsByTys f (t : ts) hk = peelApplyKind (splitApplyKindsByTys (TApp f t) ts hk)

-- | Split @HasKind (applyTyArgs f ts1)@ along 'RCoArgs'.
splitApplyKindsByRArgsL ::
    forall (f :: Ty) sig g rargs drs ts1 ts2 k.
    RCoArgs sig g rargs drs ts1 ts2 ->
    HasKind sig g (applyTyArgs f ts1) k ->
    ApplyKindSplit sig g f ts1
splitApplyKindsByRArgsL RCoArgsNil hk = ApplyKindSplit hk HKLNil
splitApplyKindsByRArgsL (RCoArgsNom _ rest) hk = peelApplyKind (splitApplyKindsByRArgsL rest hk)
splitApplyKindsByRArgsL (RCoArgsRep _ rest) hk = peelApplyKind (splitApplyKindsByRArgsL rest hk)
splitApplyKindsByRArgsL (RCoArgsPhant rest) hk = peelApplyKind (splitApplyKindsByRArgsL rest hk)

-- | Split @HasKind (applyTyArgs f ts2)@ along 'RCoArgs'.
splitApplyKindsByRArgsR ::
    forall (f :: Ty) sig g rargs drs ts1 ts2 k.
    RCoArgs sig g rargs drs ts1 ts2 ->
    HasKind sig g (applyTyArgs f ts2) k ->
    ApplyKindSplit sig g f ts2
splitApplyKindsByRArgsR RCoArgsNil hk = ApplyKindSplit hk HKLNil
splitApplyKindsByRArgsR (RCoArgsNom _ rest) hk = peelApplyKind (splitApplyKindsByRArgsR rest hk)
splitApplyKindsByRArgsR (RCoArgsRep _ rest) hk = peelApplyKind (splitApplyKindsByRArgsR rest hk)
splitApplyKindsByRArgsR (RCoArgsPhant rest) hk = peelApplyKind (splitApplyKindsByRArgsR rest hk)

-- | Pair of kinding lists split along @appendTys pre (mid : post)@.
type SplitHKL :: Sig -> List Entry -> List Ty -> List Ty -> Type
data SplitHKL sig g pre post where
    SplitHKL :: HasKindList sig g pre -> HasKindList sig g post -> SplitHKL sig g pre post

-- | Split a 'HasKindList' along @appendTys pre (mid : post)@.
splitAppendHKL ::
    forall sig g.
    foreach (pre :: List Ty) (mid :: Ty) (post :: List Ty) ->
    HasKindList sig g (appendTys pre (mid : post)) ->
    SplitHKL sig g pre post
splitAppendHKL [] _ _ (HKLCons _ hpost) = SplitHKL HKLNil hpost
splitAppendHKL (_ : pre) mid post (HKLCons ht rest) = case splitAppendHKL pre mid post rest of
    SplitHKL hpre hpost -> SplitHKL (HKLCons ht hpre) hpost

-- | Soundness of 'bumpTys' on a 'HasKindList' at a fixed point.
bumpHKLTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasKindList sig g us ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) us req
bumpHKLTysOk _ _ [] _ _ _ _ HKLNil _ = RTysNil
bumpHKLTysOk rt d (u : us) req rs sh cl (HKLCons hu hus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh cl hu le1)
            (bumpHKLTysOk rt d us req rs1 sh cl hus le)

-- | Soundness of 'bumpTys' on 'KRepTys' at a fixed point.
bumpKRepTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (us :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KRepTys sig g us ->
    RolesLe (bumpTys rt d us req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) us req
bumpKRepTysOk _ _ [] _ _ _ _ KRepTysNil _ = RTysNil
bumpKRepTysOk rt d (u : us) req rs sh cl (KRepTysCons hu hus) le =
    let rs1 = bumpTy rt d u req rs
        le1 = rolesLeTrans (bumpTysMono rt d us req rs1) le
     in RTysCons
            (bumpTyOk rt d u req rs sh cl hu le1)
            (bumpKRepTysOk rt d us req rs1 sh cl hus le)

-- | Soundness of 'bumpTys' on the representation list of 'KUTupleTys' at a fixed point.
bumpKUTupleRepsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (reps :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KUTupleTys sig g reps ts ->
    RolesLe (bumpTys rt d reps req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) reps req
bumpKUTupleRepsOk _ _ [] _ _ _ _ KUTupleTysNil _ = RTysNil
bumpKUTupleRepsOk rt d (r : reps) req rs sh cl (KUTupleTysCons hr _ rest) le =
    let rs1 = bumpTy rt d r req rs
        le1 = rolesLeTrans (bumpTysMono rt d reps req rs1) le
     in RTysCons
            (bumpTyOk rt d r req rs sh cl hr le1)
            (bumpKUTupleRepsOk rt d reps req rs1 sh cl rest le)

-- | Soundness of 'bumpTys' on the element types of 'KUTupleTys' at a fixed point.
bumpKUTupleTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (ts :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    KUTupleTys sig g reps ts ->
    RolesLe (bumpTys rt d ts req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) ts req
bumpKUTupleTysOk _ _ [] _ _ _ _ KUTupleTysNil _ = RTysNil
bumpKUTupleTysOk rt d (t : ts) req rs sh cl (KUTupleTysCons _ ht rest) le =
    let rs1 = bumpTy rt d t req rs
        le1 = rolesLeTrans (bumpTysMono rt d ts req rs1) le
     in RTysCons
            (bumpTyOk rt d t req rs sh cl ht le1)
            (bumpKUTupleTysOk rt d ts req rs1 sh cl rest le)

-- | Soundness of 'bumpTy' at 'RNom' for a 'RuntimeType'.
bumpRuntimeOk ::
    foreach (rt :: RoleTable) (d :: Nat) (t :: Ty) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    RuntimeType sig g h t ->
    RolesLe (bumpTy rt d t RNom rs) rsFin ->
    RoleTy rt (prependNom d rsFin) t RNom
bumpRuntimeOk rt d t rs sh cl (RuntimeType _ hk) le = bumpTyOk rt d t RNom rs sh cl hk le

-- | Soundness of 'bumpSubMult' at a fixed point.
bumpSubMultOk ::
    foreach (rt :: RoleTable) (d :: Nat) (sc :: SubMultCo) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SubMultHas sig g sc t1 t2 ->
    RolesLe (bumpSubMult rt d sc rs) rsFin ->
    RoleSubMultCo rt (prependNom d rsFin) sc
bumpSubMultOk _ _ (SMCoRefl _) _ _ _ SMRefl _ = RSMRefl
bumpSubMultOk rt d (SMCoOne _ mf w ha hb a b) rs sh cl (SMOne hmf hw ra rb) le =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d w RNom rs1
        rs3 = bumpTy rt d ha RNom rs2
        rs4 = bumpTy rt d hb RNom rs3
        rs5 = bumpTy rt d a RNom rs4
        le5 = rolesLeTrans (bumpTyMono rt d b RNom rs5) le
        le4 = rolesLeTrans (bumpTyMono rt d a RNom rs4) le5
        le3 = rolesLeTrans (bumpTyMono rt d hb RNom rs3) le4
        le2 = rolesLeTrans (bumpTyMono rt d ha RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d w RNom rs1) le2
     in RSMOne
            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
            (bumpTyOk rt d w RNom rs1 sh cl hw le2)
            (bumpTyOk rt d ha RNom rs2 sh cl (KTypeHead (runtimeTypeRepKind ra)) le3)
            (bumpTyOk rt d hb RNom rs3 sh cl (KTypeHead (runtimeTypeRepKind rb)) le4)
            (bumpRuntimeOk rt d a rs4 sh cl ra le5)
            (bumpRuntimeOk rt d b rs5 sh cl rb le)
bumpSubMultOk rt d (SMCoArr _ mf mp ha hb c1 c2) rs sh cl (SMArr hmf hmp ra _ rb _ dc1 dc2) le =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d mp RNom rs1
        rs3 = bumpTy rt d ha RNom rs2
        rs4 = bumpTy rt d hb RNom rs3
        rs5 = bumpSubMult rt d c1 rs4
        le5 = rolesLeTrans (bumpSubMultMono rt d c2 rs5) le
        le4 = rolesLeTrans (bumpSubMultMono rt d c1 rs4) le5
        le3 = rolesLeTrans (bumpTyMono rt d hb RNom rs3) le4
        le2 = rolesLeTrans (bumpTyMono rt d ha RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d mp RNom rs1) le2
     in RSMArr
            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
            (bumpTyOk rt d mp RNom rs1 sh cl hmp le2)
            (bumpTyOk rt d ha RNom rs2 sh cl (KTypeHead (runtimeTypeRepKind ra)) le3)
            (bumpTyOk rt d hb RNom rs3 sh cl (KTypeHead (runtimeTypeRepKind rb)) le4)
            (bumpSubMultOk rt d c1 rs4 sh cl dc1 le5)
            (bumpSubMultOk rt d c2 rs5 sh cl dc2 le)
bumpSubMultOk rt d (SMCoAll _ mf k c) rs sh cl (SMAll hmf wk _ _ dc) le =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpKind rt d k rs1
        le2 = rolesLeTrans (bumpSubMultMono rt (Succ d) c rs2) le
        le1 = rolesLeTrans (bumpKindMono rt d k rs1) le2
     in RSMAll
            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
            (bumpKindOk rt d k rs1 sh cl wk le2)
            (bumpSubMultOk rt (Succ d) c rs2 sh (CLCons cl) dc le)
bumpSubMultOk rt d (SMCoPi _ _ mp a c) rs sh cl (SMPi _ _ hmp ha _ _ dc) le =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d a RNom rs1
        le2 = rolesLeTrans (bumpSubMultMono rt (Succ d) c rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d a RNom rs1) le2
     in RSMPi
            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
            (bumpTyOk rt d a RNom rs1 sh cl ha le2)
            (bumpSubMultOk rt (Succ d) c rs2 sh (CLCons cl) dc le)
bumpSubMultOk rt d (SMCoTrans c1 c2) rs sh cl (SMTrans dc1 dc2) le =
    let rs1 = bumpSubMult rt d c1 rs
        le1 = rolesLeTrans (bumpSubMultMono rt d c2 rs1) le
     in RSMTrans
            (bumpSubMultOk rt d c1 rs sh cl dc1 le1)
            (bumpSubMultOk rt d c2 rs1 sh cl dc2 le)

-- | Soundness of 'bumpSizeSub' at a fixed point.
bumpSizeSubOk ::
    foreach (rt :: RoleTable) (d :: Nat) (sc :: SizeSubEv) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SizeSubHas sig g sc a b ->
    RolesLe (bumpSizeSub rt d sc rs) rsFin ->
    RoleSizeSubEv rt (prependNom d rsFin) sc
bumpSizeSubOk _ d (SSubVar x) rs _ cl (SSubVarEv l) le = case lookupBumpVar d x RNom rs cl l le of
    ExRoleGe lr g -> RSSubVar lr g
bumpSizeSubOk rt d (SubCast c _) rs sh cl (SSubCast dc _ _ _ _) le =
    RSSubCast (bumpSizeSubOk rt d c rs sh cl dc le)
bumpSizeSubOk rt d (SubRefl a) rs sh cl (SSubRefl ha) le =
    RSSubRefl (bumpTyOk rt d a RNom rs sh cl ha le)
bumpSizeSubOk rt d (SubTrans s1 s2) rs sh cl (SSubTrans d1 d2) le =
    let rs1 = bumpSizeSub rt d s1 rs
        le1 = rolesLeTrans (bumpSizeSubMono rt d s2 rs1) le
     in RSSubTrans
            (bumpSizeSubOk rt d s1 rs sh cl d1 le1)
            (bumpSizeSubOk rt d s2 rs1 sh cl d2 le)
bumpSizeSubOk rt d (SubFun _ mf mp s1 s2) rs sh cl (SSubFun hmf hmp _ _ _ _ d1 d2) le =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d mp RNom rs1
        rs3 = bumpSizeSub rt d s1 rs2
        le3 = rolesLeTrans (bumpSizeSubMono rt d s2 rs3) le
        le2 = rolesLeTrans (bumpSizeSubMono rt d s1 rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d mp RNom rs1) le2
     in RSSubFun
            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
            (bumpTyOk rt d mp RNom rs1 sh cl hmp le2)
            (bumpSizeSubOk rt d s1 rs2 sh cl d1 le3)
            (bumpSizeSubOk rt d s2 rs3 sh cl d2 le)
bumpSizeSubOk rt d (SubDelay _ i k f h _ pw) rs sh cl (SSubDelay _ _ hi hk hf hh _ dpw) le =
    let rs1 = bumpTy rt d i RNom rs
        rs2 = bumpTy rt d k RNom rs1
        rs3 = bumpTy rt d f RNom rs2
        rs4 = bumpTy rt d h RNom rs3
        le4 = rolesLeTrans (bumpSizeSubMono rt (Succ (Succ d)) pw rs4) le
        le3 = rolesLeTrans (bumpTyMono rt d h RNom rs3) le4
        le2 = rolesLeTrans (bumpTyMono rt d f RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d k RNom rs1) le2
     in RSSubDelay
            (bumpTyOk rt d i RNom rs sh cl hi le1)
            (bumpTyOk rt d k RNom rs1 sh cl hk le2)
            (bumpTyOk rt d f RNom rs2 sh cl hf le3)
            (bumpTyOk rt d h RNom rs3 sh cl hh le4)
            (bumpSizeSubOk rt (Succ (Succ d)) pw rs4 sh (CLCons (CLCons cl)) dpw le)
bumpSizeSubOk rt d (SubCov _ c pre post i j _) rs sh cl (SSubCov _ _ _ hk1 _ hi hj _ _) le =
    case splitApplyKindsByTys (TCon c) (appendTys pre (i : post)) hk1 of
        ApplyKindSplit _ hAll -> case splitAppendHKL pre i post hAll of
            SplitHKL hpre hpost ->
                let rs1 = bumpTys rt d pre RNom rs
                    rs2 = bumpTys rt d post RNom rs1
                    rs3 = bumpTy rt d i RNom rs2
                    le3 = rolesLeTrans (bumpTyMono rt d j RNom rs3) le
                    le2 = rolesLeTrans (bumpTyMono rt d i RNom rs2) le3
                    le1 = rolesLeTrans (bumpTysMono rt d post RNom rs1) le2
                 in RSSubCov
                        (bumpHKLTysOk rt d pre RNom rs sh cl hpre le1)
                        (bumpHKLTysOk rt d post RNom rs1 sh cl hpost le2)
                        (bumpTyOk rt d i RNom rs2 sh cl hi le3)
                        (bumpTyOk rt d j RNom rs3 sh cl hj le)
bumpSizeSubOk rt d (SubContra _ c pre post i j _) rs sh cl (SSubContra _ _ _ hk1 _ hi hj _ _) le =
    case splitApplyKindsByTys (TCon c) (appendTys pre (i : post)) hk1 of
        ApplyKindSplit _ hAll -> case splitAppendHKL pre i post hAll of
            SplitHKL hpre hpost ->
                let rs1 = bumpTys rt d pre RNom rs
                    rs2 = bumpTys rt d post RNom rs1
                    rs3 = bumpTy rt d i RNom rs2
                    le3 = rolesLeTrans (bumpTyMono rt d j RNom rs3) le
                    le2 = rolesLeTrans (bumpTyMono rt d i RNom rs2) le3
                    le1 = rolesLeTrans (bumpTysMono rt d post RNom rs1) le2
                 in RSSubContra
                        (bumpHKLTysOk rt d pre RNom rs sh cl hpre le1)
                        (bumpHKLTysOk rt d post RNom rs1 sh cl hpost le2)
                        (bumpTyOk rt d i RNom rs2 sh cl hi le3)
                        (bumpTyOk rt d j RNom rs3 sh cl hj le)

-- | Soundness of 'bumpCloseCo' at a fixed point.
bumpCloseCoOk ::
    foreach (rt :: RoleTable) (d :: Nat) (tgt :: CloseCoTarget) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    CloseCoTargetOk sig g tgt ->
    RolesLe (bumpCloseCo rt d tgt rs) rsFin ->
    RoleCloseCoTarget rt (prependNom d rsFin) tgt
bumpCloseCoOk rt d (CCTCon c pre post _) rs sh cl (CCTOkCon _ _ _ kInf _ _) le =
    case splitApplyKindsByTys (TCon c) (appendTys pre (TSizeInfty : post)) kInf of
        ApplyKindSplit _ hAll -> case splitAppendHKL pre TSizeInfty post hAll of
            SplitHKL hpre hpost ->
                let rs1 = bumpTys rt d pre RNom rs
                    le1 = rolesLeTrans (bumpTysMono rt d post RNom rs1) le
                 in RCCTCon
                        (bumpHKLTysOk rt d pre RNom rs sh cl hpre le1)
                        (bumpHKLTysOk rt d post RNom rs1 sh cl hpost le)
bumpCloseCoOk rt d (CCTDelay mf fn) rs sh cl (CCTOkDelay hmf hfn) le =
    let rs1 = bumpTy rt d mf RNom rs
        le1 = rolesLeTrans (bumpTyMono rt d fn RNom rs1) le
     in RCCTDelay (bumpTyOk rt d mf RNom rs sh cl hmf le1) (bumpTyOk rt d fn RNom rs1 sh cl hfn le)
bumpCloseCoOk rt d (CCTArr _ mf mp a tgt) rs sh cl (CCTOkArr hmf hmp ha dok) le =
    let rs1 = bumpTy rt d mf RNom rs
        rs2 = bumpTy rt d mp RNom rs1
        rs3 = bumpTy rt d a RNom rs2
        le3 = rolesLeTrans (bumpCloseCoMono rt d tgt rs3) le
        le2 = rolesLeTrans (bumpTyMono rt d a RNom rs2) le3
        le1 = rolesLeTrans (bumpTyMono rt d mp RNom rs1) le2
     in RCCTArr
            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
            (bumpTyOk rt d mp RNom rs1 sh cl hmp le2)
            (bumpTyOk rt d a RNom rs2 sh cl ha le3)
            (bumpCloseCoOk rt d tgt rs3 sh cl dok le)

-- | Soundness of 'bumpRArgs' on 'RCoArgs' at a fixed point.
bumpRCoArgsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (rargs :: List RArg) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    RCoArgs sig g rargs drs ts1 ts2 ->
    HasKindList sig g ts1 ->
    HasKindList sig g ts2 ->
    RolesLe (bumpRArgs rt d rargs rs) rsFin ->
    RoleRArgs rt (prependNom d rsFin) rargs
bumpRCoArgsOk rt d args rs sh cl proof hs1 hs2 le =
    forceRArgHead
        args
        ( case proof of
            RCoArgsNil -> case hs1 of
                HKLNil -> case hs2 of
                    HKLNil -> RRANil
            RCoArgsNom _ rest -> case args of
                RANom _ : rargs -> case hs1 of
                    HKLCons _ h1s -> case hs2 of
                        HKLCons _ h2s ->
                            RRANom (bumpRCoArgsOk rt d rargs rs sh cl rest h1s h2s le)
            RCoArgsRep dr rest -> case args of
                RARep r : rargs -> case hs1 of
                    HKLCons _ h1s -> case hs2 of
                        HKLCons _ h2s ->
                            let rs1 = bumpRCo rt d r rs
                                le1 = rolesLeTrans (bumpRArgsMono rt d rargs rs1) le
                             in RRARep
                                    (bumpRCoOk rt d r rs sh cl dr le1)
                                    (bumpRCoArgsOk rt d rargs rs1 sh cl rest h1s h2s le)
            RCoArgsPhant rest -> case args of
                RAPhant t1 t2 : rargs -> case hs1 of
                    HKLCons ht1 h1s -> case hs2 of
                        HKLCons ht2 h2s ->
                            let rs1 = bumpTy rt d t1 RNom rs
                                rs2 = bumpTy rt d t2 RNom rs1
                                le2 = rolesLeTrans (bumpRArgsMono rt d rargs rs2) le
                                le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
                             in RRAPhant
                                    (bumpTyOk rt d t1 RNom rs sh cl ht1 le1)
                                    (bumpTyOk rt d t2 RNom rs1 sh cl ht2 le2)
                                    (bumpRCoArgsOk rt d rargs rs2 sh cl rest h1s h2s le)
        )

-- | Force the argument tag before the typing derivation, if present.
forceRArgHead :: List RArg -> a -> a
forceRArgHead [] x = x
forceRArgHead (!_ : _) x = x

-- | Soundness of 'bumpRArgs' on coercion arguments from 'SlotsOk'.
bumpSlotsOkKos ::
    foreach (rt :: RoleTable) (d :: Nat) (kos :: List RArg) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SlotsOkM m sig g slots xs kos es env ->
    RolesLe (bumpRArgs rt d kos rs) rsFin ->
    RoleRArgs rt (prependNom d rsFin) kos
bumpSlotsOkKos rt d !args rs sh cl proof le = case proof of
    SlotsNil -> RRANil
    SlotsEx _ rest -> bumpSlotsOkKos rt d args rs sh cl rest le
    SlotsEq _ rest -> case args of
        RANom _ : kos ->
            RRANom (bumpSlotsOkKos rt d kos rs sh cl rest le)
    SlotsEqR dko rest -> case args of
        RARep ko : kos ->
            let rs1 = bumpRCo rt d ko rs
                le1 = rolesLeTrans (bumpRArgsMono rt d kos rs1) le
             in RRARep
                    (bumpRCoOk rt d ko rs sh cl dko le1)
                    (bumpSlotsOkKos rt d kos rs1 sh cl rest le)
    SlotsSizeOrd _ rest -> case args of
        RASizeOrd _ : kos ->
            RRASizeOrd (bumpSlotsOkKos rt d kos rs sh cl rest le)
    SlotsPrim _ rest -> forceRArgHead args (bumpSlotsOkKos rt d args rs sh cl rest le)
    SlotsField _ _ rest -> forceRArgHead args (bumpSlotsOkKos rt d args rs sh cl rest le)

-- | Demand the syntax tag before the indexed derivation.
{-# NOINLINE forceRCoTag #-}
forceRCoTag :: RCo -> a -> a
forceRCoTag !_ proof = proof

-- | Soundness of 'bumpRCo' at a fixed point.
bumpRCoOk ::
    foreach (rt :: RoleTable) (d :: Nat) (rco :: RCo) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    RCoHas sig g rco t1 t2 ->
    RolesLe (bumpRCo rt d rco rs) rsFin ->
    RoleRCo rt (prependNom d rsFin) rco
bumpRCoOk rt d rco rs sh cl proof le =
    forceRCoTag
        rco
        ( case proof of
            RCRefl ht -> case rco of
                RCoRefl t -> RRCRefl (bumpTyOk rt d t RNom rs sh cl ht le)
            RCVar l -> case rco of
                RCoVar x -> case lookupBumpVar d x RNom rs cl l le of
                    ExRoleGe lr g -> RRCVar lr g
            RCCoArrRR dr -> case rco of
                RCoRCoArrR r -> RRCCoArrRR (bumpRCoOk rt d r rs sh cl dr le)
            RCCoArrLR dr -> case rco of
                RCoRCoArrL r -> RRCCoArrLR (bumpRCoOk rt d r rs sh cl dr le)
            RCSym dr -> case rco of
                RCoSym r -> RRCSym (bumpRCoOk rt d r rs sh cl dr le)
            RCTrans d1 d2 -> case rco of
                RCoTrans r1 r2 ->
                    let rs1 = bumpRCo rt d r1 rs
                        le1 = rolesLeTrans (bumpRCoMono rt d r2 rs1) le
                     in RRCTrans (bumpRCoOk rt d r1 rs sh cl d1 le1) (bumpRCoOk rt d r2 rs1 sh cl d2 le)
            RCSub _ -> case rco of
                RCoSub _ -> RRCSub
            RCNew _ ka -> case rco of
                RCoNew _ ts ->
                    RRCNew (bumpKArgsTysOk rt d ts RNom rs sh cl ka le)
            RCArr hmf _ _ _ dr1 _ _ dr2 _ _ -> case rco of
                RCoArr _ mf _ r1 r2 ->
                    let rs1 = bumpTy rt d mf RNom rs
                        rs2 = bumpRCo rt d r1 rs1
                        le2 = rolesLeTrans (bumpRCoMono rt d r2 rs2) le
                        le1 = rolesLeTrans (bumpRCoMono rt d r1 rs1) le2
                     in RRCArr
                            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
                            (bumpRCoOk rt d r1 rs1 sh cl dr1 le2)
                            (bumpRCoOk rt d r2 rs2 sh cl dr2 le)
            RCAll hmf wk _ _ dr -> case rco of
                RCoAll _ mf k r ->
                    let rs1 = bumpTy rt d mf RNom rs
                        rs2 = bumpKind rt d k rs1
                        le2 = rolesLeTrans (bumpRCoMono rt (Succ d) r rs2) le
                        le1 = rolesLeTrans (bumpKindMono rt d k rs1) le2
                     in RRCAll
                            (bumpTyOk rt d mf RNom rs sh cl hmf le1)
                            (bumpKindOk rt d k rs1 sh cl wk le2)
                            (bumpRCoOk rt (Succ d) r rs2 sh (CLCons cl) dr le)
            RCAllD _ _ _ _ _ _ _ _ _ drb -> case rco of
                RCoAllD _ _ _ rb ->
                    RRCAllD (bumpRCoOk rt (Succ d) rb rs sh (CLCons cl) drb le)
            RCExists dr _ _ -> case rco of
                RCoExists _ r ->
                    RRCExists (bumpRCoOk rt d r rs sh cl dr le)
            RCReplay _ _ dOrig dCur _ _ -> case rco of
                RCoReplay _ _ orig cur ->
                    let rs1 = bumpExpr rt d orig rs
                        le1 = rolesLeTrans (bumpExprMono rt d cur rs1) le
                     in RRCReplay (bumpExprOk rt d orig rs sh cl dOrig le1) (bumpExprOk rt d cur rs1 sh cl dCur le)
            RCPackKind _ dp _ dco -> case rco of
                RCoPackPush _ _ pkg co ->
                    let rs1 = bumpExpr rt d pkg rs
                        le1 = rolesLeTrans (bumpRCoMono rt d co rs1) le
                     in RRCPackPush (bumpExprOk rt d pkg rs sh cl dp le1) (bumpRCoOk rt d co rs1 sh cl dco le)
            RCPackField _ _ dp _ dco -> case rco of
                RCoPackPush _ _ pkg co ->
                    let rs1 = bumpExpr rt d pkg rs
                        le1 = rolesLeTrans (bumpRCoMono rt d co rs1) le
                     in RRCPackPush (bumpExprOk rt d pkg rs sh cl dp le1) (bumpRCoOk rt d co rs1 sh cl dco le)
            RCPi _ hmp ha _ _ dr -> case rco of
                RCoPi _ _ _ mp a r ->
                    let rs1 = bumpTy rt d mp RNom rs
                        rs2 = bumpTy rt d a RNom rs1
                        le2 = rolesLeTrans (bumpRCoMono rt (Succ d) r rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d a RNom rs1) le2
                     in RRCPi
                            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
                            (bumpTyOk rt d a RNom rs1 sh cl ha le2)
                            (bumpRCoOk rt (Succ d) r rs2 sh (CLCons cl) dr le)
            RCPiD _ _ _ _ _ _ _ _ _ dc2 -> case rco of
                RCoPiD _ _ _ _ _ c2 ->
                    RRCPiD (bumpRCoOk rt (Succ d) c2 rs sh (CLCons cl) dc2 le)
            RCCon _ _ drargs hk1 hk2 -> case rco of
                RCoCon c rargs ->
                    case (splitApplyKindsByRArgsL @(TCon c) drargs hk1, splitApplyKindsByRArgsR @(TCon c) drargs hk2) of
                        (ApplyKindSplit _ h1s, ApplyKindSplit _ h2s) ->
                            RRCCon (bumpRCoArgsOk rt d rargs rs sh cl drargs h1s h2s le)
            RCApp dr _ _ _ -> case rco of
                RCoApp r _ -> RRCApp (bumpRCoOk rt d r rs sh cl dr le)
            RCFunDom _ _ dr -> case rco of
                RCoFunDom r -> RRCFunDom (bumpRCoOk rt d r rs sh cl dr le)
            RCFunInst _ _ dr de -> case rco of
                RCoFunInst r e ->
                    let rs1 = bumpRCo rt d r rs
                        le1 = rolesLeTrans (bumpExprMono rt d e rs1) le
                     in RRCFunInst (bumpRCoOk rt d r rs sh cl dr le1) (bumpExprOk rt d e rs1 sh cl de le)
            RCDom dr -> case rco of
                RCoDom r -> RRCDom (bumpRCoOk rt d r rs sh cl dr le)
            RCCod dr -> case rco of
                RCoCod r -> RRCCod (bumpRCoOk rt d r rs sh cl dr le)
            RCSoloField _ _ dr -> case rco of
                RCoSoloField r -> RRCSoloField (bumpRCoOk rt d r rs sh cl dr le)
            RCInst dr ht -> case rco of
                RCoInst r t ->
                    let rs1 = bumpRCo rt d r rs
                        le1 = rolesLeTrans (bumpTyMono rt d t RNom rs1) le
                     in RRCInst (bumpRCoOk rt d r rs sh cl dr le1) (bumpTyOk rt d t RNom rs1 sh cl ht le)
            RCInstK dr ht -> case rco of
                RCoInstK r t ->
                    let rs1 = bumpRCo rt d r rs
                        le1 = rolesLeTrans (bumpTyMono rt d t RNom rs1) le
                     in RRCInstK (bumpRCoOk rt d r rs sh cl dr le1) (bumpTyOk rt d t RNom rs1 sh cl ht le)
            RCInstArr _ dr ht -> case rco of
                RCoInstArr r t ->
                    let rs1 = bumpRCo rt d r rs
                        le1 = rolesLeTrans (bumpTyMono rt d t RNom rs1) le
                     in RRCInstArr (bumpRCoOk rt d r rs sh cl dr le1) (bumpTyOk rt d t RNom rs1 sh cl ht le)
            RCPiDom dr -> case rco of
                RCoPiDom r -> RRCPiDom (bumpRCoOk rt d r rs sh cl dr le)
            RCInstR dr de -> case rco of
                RCoInstR r e ->
                    let rs1 = bumpRCo rt d r rs
                        le1 = rolesLeTrans (bumpExprMono rt d e rs1) le
                     in RRCInstR (bumpRCoOk rt d r rs sh cl dr le1) (bumpExprOk rt d e rs1 sh cl de le)
            RCCoInst dr _ -> case rco of
                RCoCoInst r _ -> RRCCoInst (bumpRCoOk rt d r rs sh cl dr le)
            RCCoInstR d1 d2 -> case rco of
                RCoRCoInst r1 r2 ->
                    let rs1 = bumpRCo rt d r1 rs
                        le1 = rolesLeTrans (bumpRCoMono rt d r2 rs1) le
                     in RRCCoInstR (bumpRCoOk rt d r1 rs sh cl d1 le1) (bumpRCoOk rt d r2 rs1 sh cl d2 le)
            RCField dr _ _ _ _ _ _ _ slOk _ _ -> case rco of
                RCoField _ _ xs kos es r ->
                    let rs1 = bumpTys rt d xs RNom rs
                        rs2 = bumpRArgs rt d kos rs1
                        rs3 = bumpExprs rt d es rs2
                        le3 = rolesLeTrans (bumpRCoMono rt d r rs3) le
                        le2 = rolesLeTrans (bumpExprsMono rt d es rs2) le3
                        le1 = rolesLeTrans (bumpRArgsMono rt d kos rs1) le2
                     in RRCField
                            (bumpSlotsOkXs rt d xs rs sh cl slOk le1)
                            (bumpSlotsOkKos rt d kos rs1 sh cl slOk le2)
                            (bumpSlotsOkEs rt d es rs2 sh cl slOk le3)
                            (bumpRCoOk rt d r rs3 sh cl dr le)
            RCSizeArr _ dr _ _ _ _ -> case rco of
                RCoSizeArr _ r ->
                    RRCSizeArr (bumpRCoOk rt d r rs sh cl dr le)
            RCSizeArrCod dr -> case rco of
                RCoSizeArrCod r ->
                    RRCSizeArrCod (bumpRCoOk rt d r rs sh cl dr le)
            RCUTuple drcos k1 _ -> case rco of
                RCoUTuple reps rcos ->
                    let rs1 = bumpTys rt d reps RNom rs
                        le1 = rolesLeTrans (bumpRCosMono rt d rcos rs1) le
                     in RRCUTuple
                            (bumpKUTupleRepsOk rt d reps RNom rs sh cl k1 le1)
                            (bumpRCoListOk rt d rcos rs1 sh cl drcos le)
            RCUTupleElem dr _ _ -> case rco of
                RCoUTupleElem _ r ->
                    RRCUTupleElem (bumpRCoOk rt d r rs sh cl dr le)
            RCUSum drcos k1 _ -> case rco of
                RCoUSum reps rcos ->
                    let rs1 = bumpTys rt d reps RNom rs
                        le1 = rolesLeTrans (bumpRCosMono rt d rcos rs1) le
                     in RRCUSum
                            (bumpKUTupleRepsOk rt d reps RNom rs sh cl k1 le1)
                            (bumpRCoListOk rt d rcos rs1 sh cl drcos le)
            RCUSumElem dr _ _ -> case rco of
                RCoUSumElem _ r ->
                    RRCUSumElem (bumpRCoOk rt d r rs sh cl dr le)
        )

-- | Soundness of 'bumpRCos' on 'RCoList' at a fixed point.
bumpRCoListOk ::
    foreach (rt :: RoleTable) (d :: Nat) (rcos :: List RCo) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    RCoList sig g rcos ts1 ts2 ->
    RolesLe (bumpRCos rt d rcos rs) rsFin ->
    RoleRCos rt (prependNom d rsFin) rcos
bumpRCoListOk _ _ [] _ _ _ RCoListNil _ = RRCsNil
bumpRCoListOk rt d (r : rcos) rs sh cl (RCoListCons dr rest) le =
    let rs1 = bumpRCo rt d r rs
        le1 = rolesLeTrans (bumpRCosMono rt d rcos rs1) le
     in RRCsCons
            (bumpRCoOk rt d r rs sh cl dr le1)
            (bumpRCoListOk rt d rcos rs1 sh cl rest le)

-- | Demand the syntax tag before the indexed derivation.
{-# NOINLINE forceExprTag #-}
forceExprTag :: Expr -> a -> a
forceExprTag (ETy !_) proof = proof
forceExprTag !_ proof = proof

-- | Soundness of 'bumpExpr' at a fixed point.
bumpExprOk ::
    foreach (rt :: RoleTable) (d :: Nat) (e :: Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    HasTypeM m sig g e a ->
    RolesLe (bumpExpr rt d e rs) rsFin ->
    RoleExpr rt (prependNom d rsFin) e
bumpExprOk rt d subject rs sh cl proof le =
    forceExprTag
        subject
        ( case proof of
            TyMatch -> case subject of
                EMatch _ -> REMatch
            TyMultOne -> case subject of
                EMultOne -> REMultOne
            TyMultMany -> case subject of
                EMultMany -> REMultMany
            TyMultMul dp dq -> case subject of
                EMultMul p q ->
                    REMultMul
                        (bumpExprOk rt d p rs sh cl dp (rolesLeTrans (bumpExprMono rt d q (bumpExpr rt d p rs)) le))
                        (bumpExprOk rt d q (bumpExpr rt d p rs) sh cl dq le)
            TySize0 -> case subject of
                ESize0 -> RESize0
            TySizeUp di -> case subject of
                ESizeUp i -> RESizeUp (bumpExprOk rt d i rs sh cl di le)
            TySizeMax di dj -> case subject of
                ESizeMax i j ->
                    RESizeMax
                        (bumpExprOk rt d i rs sh cl di (rolesLeTrans (bumpExprMono rt d j (bumpExpr rt d i rs)) le))
                        (bumpExprOk rt d j (bumpExpr rt d i rs) sh cl dj le)
            TySizeFin di -> case subject of
                ESizeFin i -> RESizeFin (bumpExprOk rt d i rs sh cl di le)
            TySizeInfty -> case subject of
                ESizeInfty -> RESizeInfty
            TyVar l -> case subject of
                EVar x -> case lookupBumpVar d x RNom rs cl l le of
                    ExRoleGe lr g -> REVar lr g
            TyVarR l -> case subject of
                EVar x -> case lookupBumpVar d x RNom rs cl l le of
                    ExRoleGe lr g -> REVar lr g
            TyVarTR l -> case subject of
                EVar x -> case lookupBumpVar d x RNom rs cl l le of
                    ExRoleGe lr g -> REVar lr g
            TyLam hmp _ ha hb _ _ -> case subject of
                ELam _ mp a b ->
                    let rs1 = bumpTy rt d mp RNom rs
                        rs2 = bumpTy rt d a RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt (Succ d) b rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d a RNom rs1) le2
                     in RELam
                            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
                            (bumpTyOk rt d a RNom rs1 sh cl ha le2)
                            (bumpExprOk rt (Succ d) b rs2 sh (CLCons cl) hb le)
            TyLamR hmp ha _ hb -> case subject of
                ELamR _ _ mp a b ->
                    let rs1 = bumpTy rt d mp RNom rs
                        rs2 = bumpTy rt d a RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt (Succ d) b rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d a RNom rs1) le2
                     in RELamR
                            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
                            (bumpTyOk rt d a RNom rs1 sh cl ha le2)
                            (bumpExprOk rt (Succ d) b rs2 sh (CLCons cl) hb le)
            TySolo _ de -> case subject of
                ESolo e ->
                    RESolo (bumpExprOk rt d e rs sh cl de le)
            TyCaseSolo _ de da _ -> case subject of
                ECaseSolo e arm ->
                    let rs1 = bumpExpr rt d e rs
                        le1 = rolesLeTrans (bumpExprMono rt d arm rs1) le
                     in RECaseSolo (bumpExprOk rt d e rs sh cl de le1) (bumpExprOk rt d arm rs1 sh cl da le)
            TyIntAdd da db -> case subject of
                EIntAdd _ a b ->
                    let rs1 = bumpExpr rt d a rs
                        le1 = rolesLeTrans (bumpExprMono rt d b rs1) le
                     in REIntAdd (bumpExprOk rt d a rs sh cl da le1) (bumpExprOk rt d b rs1 sh cl db le)
            TyPrimOp1 da -> case subject of
                EPrimOp1 _ _ a ->
                    REPrimOp1 (bumpExprOk rt d a rs sh cl da le)
            TyPrimOp2 da db -> case subject of
                EPrimOp2 _ _ a b ->
                    let rs1 = bumpExpr rt d a rs
                        le1 = rolesLeTrans (bumpExprMono rt d b rs1) le
                     in REPrimOp2 (bumpExprOk rt d a rs sh cl da le1) (bumpExprOk rt d b rs1 sh cl db le)
            TyUTuple us -> case subject of
                EUTuple reps ts es ->
                    let rs1 = bumpTys rt d reps RNom rs
                        rs2 = bumpTys rt d ts RNom rs1
                        le2 = rolesLeTrans (bumpExprsMono rt d es rs2) le
                        le1 = rolesLeTrans (bumpTysMono rt d ts RNom rs1) le2
                     in REUTuple
                            (bumpUTupleRepsOk rt d reps RNom rs sh cl us le1)
                            (bumpUTupleTysOk rt d ts RNom rs1 sh cl us le2)
                            (bumpUTupleExprsOk rt d es rs2 sh cl us le)
            TyCaseUTuple de _ hr darm -> case subject of
                ECaseUTuple e r arm ->
                    let rs1 = bumpExpr rt d e rs
                        rs2 = bumpTy rt d r RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt d arm rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
                     in RECaseUTuple
                            (bumpExprOk rt d e rs sh cl de le1)
                            (bumpRuntimeOk rt d r rs1 sh cl hr le2)
                            (bumpExprOk rt d arm rs2 sh cl darm le)
            TyUSum ku _ de -> case subject of
                EUSum reps ts _ e ->
                    let rs1 = bumpTys rt d reps RNom rs
                        rs2 = bumpTys rt d ts RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt d e rs2) le
                        le1 = rolesLeTrans (bumpTysMono rt d ts RNom rs1) le2
                     in REUSum
                            (bumpKUTupleRepsOk rt d reps RNom rs sh cl ku le1)
                            (bumpKUTupleTysOk rt d ts RNom rs1 sh cl ku le2)
                            (bumpExprOk rt d e rs2 sh cl de le)
            TyCaseUSum de _ hr darms -> case subject of
                ECaseUSum e r arms ->
                    let rs1 = bumpExpr rt d e rs
                        rs2 = bumpTy rt d r RNom rs1
                        le2 = rolesLeTrans (bumpExprsMono rt d arms rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
                     in RECaseUSum
                            (bumpExprOk rt d e rs sh cl de le1)
                            (bumpRuntimeOk rt d r rs1 sh cl hr le2)
                            (bumpUSumAltsOk rt d arms rs2 sh cl darms le)
            TyApp hf ha -> case subject of
                EApp f a ->
                    let rs1 = bumpExpr rt d f rs
                        le1 = rolesLeTrans (bumpExprMono rt d a rs1) le
                     in REApp
                            (bumpExprOk rt d f rs sh cl hf le1)
                            (bumpExprOk rt d a rs1 sh cl ha le)
            TyAppR hf ha -> case subject of
                EApp f a ->
                    let rs1 = bumpExpr rt d f rs
                        le1 = rolesLeTrans (bumpExprMono rt d a rs1) le
                     in REApp
                            (bumpExprOk rt d f rs sh cl hf le1)
                            (bumpExprOk rt d a rs1 sh cl ha le)
            TyTLam wk _ hb -> case subject of
                ETLam _ k b ->
                    let rs1 = bumpKind rt d k rs
                        le1 = rolesLeTrans (bumpExprMono rt (Succ d) b rs1) le
                     in RETLam (bumpKindOk rt d k rs sh cl wk le1) (bumpExprOk rt (Succ d) b rs1 sh (CLCons cl) hb le)
            TyTApp he ht -> case subject of
                ETApp e t ->
                    let rs1 = bumpExpr rt d e rs
                        le1 = rolesLeTrans (bumpTyMono rt d t RNom rs1) le
                     in RETApp
                            (bumpExprOk rt d e rs sh cl he le1)
                            (bumpTyOk rt d t RNom rs1 sh cl ht le)
            TyCoLam _ _ ht1 ht2 _ hb -> case subject of
                ECoLam t1 t2 b ->
                    let rs1 = bumpTy rt d t1 RNom rs
                        rs2 = bumpTy rt d t2 RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt (Succ d) b rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
                     in RECoLam
                            (bumpTyOk rt d t1 RNom rs sh cl ht1 le1)
                            (bumpTyOk rt d t2 RNom rs1 sh cl ht2 le2)
                            (bumpExprOk rt (Succ d) b rs2 sh (CLCons cl) hb le)
            TyCoLamR ht1 ht2 _ hb -> case subject of
                ECoLamR t1 t2 b ->
                    let rs1 = bumpTy rt d t1 RNom rs
                        rs2 = bumpTy rt d t2 RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt (Succ d) b rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d t2 RNom rs1) le2
                     in RECoLamR
                            (bumpTyOk rt d t1 RNom rs sh cl ht1 le1)
                            (bumpTyOk rt d t2 RNom rs1 sh cl ht2 le2)
                            (bumpExprOk rt (Succ d) b rs2 sh (CLCons cl) hb le)
            TyCoApp hf _ -> case subject of
                ECoApp f _ ->
                    RECoApp (bumpExprOk rt d f rs sh cl hf le)
            TyCoAppR hf _ -> case subject of
                ECoAppR f _ ->
                    RECoAppR (bumpExprOk rt d f rs sh cl hf le)
            TyCast he _ _ -> case subject of
                ECast e _ ->
                    RECast (bumpExprOk rt d e rs sh cl he le)
            TyCastR he drco _ -> case subject of
                ECastR e rco ->
                    let rs1 = bumpExpr rt d e rs
                        le1 = rolesLeTrans (bumpRCoMono rt d rco rs1) le
                     in RECastR (bumpExprOk rt d e rs sh cl he le1) (bumpRCoOk rt d rco rs1 sh cl drco le)
            TySubMult he dsc -> case subject of
                ESubMult e sc ->
                    let rs1 = bumpExpr rt d e rs
                        le1 = rolesLeTrans (bumpSubMultMono rt d sc rs1) le
                     in RESubMult (bumpExprOk rt d e rs sh cl he le1) (bumpSubMultOk rt d sc rs1 sh cl dsc le)
            TyPack hsc hw he -> case subject of
                EPack sc w e ->
                    let rs1 = bumpTy rt d sc RNom rs
                        rs2 = bumpTy rt d w RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt d e rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d w RNom rs1) le2
                     in REPack
                            (bumpTyOk rt d sc RNom rs sh cl hsc le1)
                            (bumpTyOk rt d w RNom rs1 sh cl hw le2)
                            (bumpExprOk rt d e rs2 sh cl he le)
            TyUnpack hmp _ hsc dp db -> case subject of
                EUnpack mp sc p _ b ->
                    let rs1 = bumpTy rt d mp RNom rs
                        rs2 = bumpTy rt d sc RNom rs1
                        rs3 = bumpExpr rt d p rs2
                        le3 = rolesLeTrans (bumpExprMono rt (Succ (Succ d)) b rs3) le
                        le2 = rolesLeTrans (bumpExprMono rt d p rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d sc RNom rs1) le2
                     in REUnpack
                            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
                            (bumpTyOk rt d sc RNom rs1 sh cl hsc le2)
                            (bumpExprOk rt d p rs2 sh cl dp le3)
                            (bumpExprOk rt (Succ (Succ d)) b rs3 sh (CLCons (CLCons cl)) db le)
            TyPrivateField _ hsc dOrig dq _ -> case subject of
                EPrivateField sc orig cur ->
                    let rs1 = bumpTy rt d sc RNom rs
                        rs2 = bumpExpr rt d orig rs1
                        le2 = rolesLeTrans (bumpExprMono rt d cur rs2) le
                        le1 = rolesLeTrans (bumpExprMono rt d orig rs1) le2
                     in REPrivateField
                            (bumpTyOk rt d sc RNom rs sh cl hsc le1)
                            (bumpExprOk rt d orig rs1 sh cl dOrig le2)
                            (bumpExprOk rt d cur rs2 sh cl dq le)
            TyObservedField _ dq dTerm _ -> case subject of
                EObservedField _ cur term ->
                    let rs1 = bumpExpr rt d cur rs
                        le1 = rolesLeTrans (bumpExprMono rt d term rs1) le
                     in REObservedField (bumpExprOk rt d cur rs sh cl dq le1) (bumpExprOk rt d term rs1 sh cl dTerm le)
            TyObservedCase _ _ hsc dp dq _ _ _ hr da -> case subject of
                EObservedCase sc p q r arms ->
                    let rs1 = bumpTy rt d sc RNom rs
                        rs2 = bumpExpr rt d p rs1
                        rs3 = bumpExpr rt d q rs2
                        rs4 = bumpTy rt d r RNom rs3
                        le4 = rolesLeTrans (bumpExprsMono rt (Succ (Succ d)) arms rs4) le
                        le3 = rolesLeTrans (bumpTyMono rt d r RNom rs3) le4
                        le2 = rolesLeTrans (bumpExprMono rt d q rs2) le3
                        le1 = rolesLeTrans (bumpExprMono rt d p rs1) le2
                     in REObservedCase
                            (bumpTyOk rt d sc RNom rs sh cl hsc le1)
                            (bumpExprOk rt d p rs1 sh cl dp le2)
                            (bumpExprOk rt d q rs2 sh cl dq le3)
                            (bumpRuntimeOk rt d r rs3 sh cl hr le4)
                            (bumpAltsOk rt (Succ (Succ d)) arms rs4 sh (CLCons (CLCons cl)) da le)
            TyUnpackNested _ _ hsc dp _ _ hr da -> case subject of
                EUnpackNested sc p r arms ->
                    let rs1 = bumpTy rt d sc RNom rs
                        rs2 = bumpExpr rt d p rs1
                        rs3 = bumpTy rt d r RNom rs2
                        le3 = rolesLeTrans (bumpExprsMono rt (Succ (Succ d)) arms rs3) le
                        le2 = rolesLeTrans (bumpTyMono rt d r RNom rs2) le3
                        le1 = rolesLeTrans (bumpExprMono rt d p rs1) le2
                     in REUnpackNested
                            (bumpTyOk rt d sc RNom rs sh cl hsc le1)
                            (bumpExprOk rt d p rs1 sh cl dp le2)
                            (bumpRuntimeOk rt d r rs2 sh cl hr le3)
                            (bumpAltsOk rt (Succ (Succ d)) arms rs3 sh (CLCons (CLCons cl)) da le)
            TyUnpackCase _ _ hsc dp _ _ hr da -> case subject of
                EUnpackCase sc p r arms ->
                    let rs1 = bumpTy rt d sc RNom rs
                        rs2 = bumpExpr rt d p rs1
                        rs3 = bumpTy rt d r RNom rs2
                        le3 = rolesLeTrans (bumpExprsMono rt (Succ d) arms rs3) le
                        le2 = rolesLeTrans (bumpTyMono rt d r RNom rs2) le3
                        le1 = rolesLeTrans (bumpExprMono rt d p rs1) le2
                     in REUnpackCase
                            (bumpTyOk rt d sc RNom rs sh cl hsc le1)
                            (bumpExprOk rt d p rs1 sh cl dp le2)
                            (bumpRuntimeOk rt d r rs2 sh cl hr le3)
                            (bumpAltsOk rt (Succ d) arms rs3 sh (CLCons cl) da le)
            TyUnpackPack hmp _ (TyPack hsc hw he) hb -> case subject of
                EUnpackPack mp sc w e body ->
                    let rs1 = bumpTy rt d mp RNom rs
                        rs2 = bumpTy rt d sc RNom rs1
                        rs3 = bumpTy rt d w RNom rs2
                        rs4 = bumpExpr rt d e rs3
                        le4 = rolesLeTrans (bumpExprMono rt (Succ (Succ d)) body rs4) le
                        le3 = rolesLeTrans (bumpExprMono rt d e rs3) le4
                        le2 = rolesLeTrans (bumpTyMono rt d w RNom rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d sc RNom rs1) le2
                     in REUnpackPack
                            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
                            (bumpTyOk rt d sc RNom rs1 sh cl hsc le2)
                            (bumpTyOk rt d w RNom rs2 sh cl hw le3)
                            (bumpExprOk rt d e rs3 sh cl he le4)
                            (bumpExprOk rt (Succ (Succ d)) body rs4 sh (CLCons (CLCons cl)) hb le)
            TyCon _ _ ka slOk -> case subject of
                ECon _ _ ts _ xs _ es ->
                    let rs1 = bumpTys rt d ts RNom rs
                        rs2 = bumpTys rt d xs RNom rs1
                        le2 = rolesLeTrans (bumpExprsMono rt d es rs2) le
                        le1 = rolesLeTrans (bumpTysMono rt d xs RNom rs1) le2
                     in RECon
                            (bumpKArgsTysOk rt d ts RNom rs sh cl ka le1)
                            (bumpSlotsOkXs rt d xs rs1 sh cl slOk le2)
                            (bumpSlotsOkEs rt d es rs2 sh cl slOk le)
            TyCaseMatch he hr hm hu -> case subject of
                ECaseMatch e r m u ->
                    let rs1 = bumpExpr rt d e rs
                        rs2 = bumpTy rt d r RNom rs1
                        rs3 = bumpExpr rt d m rs2
                        le3 = rolesLeTrans (bumpExprMono rt d u rs3) le
                        le2 = rolesLeTrans (bumpExprMono rt d m rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
                     in RECaseMatch
                            (bumpExprOk rt d e rs sh cl he le1)
                            (bumpRuntimeOk rt d r rs1 sh cl hr le2)
                            (bumpExprOk rt d m rs2 sh cl hm le3)
                            (bumpExprOk rt d u rs3 sh cl hu le)
            TyCaseLit he hr _ ds hf -> case subject of
                ECaseLit e r _ alts def ->
                    let rs1 = bumpExpr rt d e rs
                        rs2 = bumpTy rt d r RNom rs1
                        rs3 = bumpExprs rt (Succ d) alts rs2
                        le3 = rolesLeTrans (bumpExprMono rt (Succ d) def rs3) le
                        le2 = rolesLeTrans (bumpExprsMono rt (Succ d) alts rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
                     in RECaseLit
                            (bumpExprOk rt d e rs sh cl he le1)
                            (bumpRuntimeOk rt d r rs1 sh cl hr le2)
                            (bumpLitBranches rt (Succ d) alts rs2 sh (CLCons cl) ds le3)
                            (bumpExprOk rt (Succ d) def rs3 sh (CLCons cl) hf le)
            TyCase hq he _ _ hr altsOk -> case subject of
                ECase q e r alts ->
                    let rs1 = bumpTy rt d q RNom rs
                        rs2 = bumpExpr rt d e rs1
                        rs3 = bumpTy rt d r RNom rs2
                        le3 = rolesLeTrans (bumpExprsMono rt d alts rs3) le
                        le2 = rolesLeTrans (bumpTyMono rt d r RNom rs2) le3
                        le1 = rolesLeTrans (bumpExprMono rt d e rs1) le2
                     in RECase
                            (bumpTyOk rt d q RNom rs sh cl hq le1)
                            (bumpExprOk rt d e rs1 sh cl he le2)
                            (bumpRuntimeOk rt d r rs2 sh cl hr le3)
                            (bumpAltsOk rt d alts rs3 sh cl altsOk le)
            TyCaseR hq he hi _ _ _ hr altsROk -> case subject of
                ECaseR q i e _ r alts ->
                    let rs1 = bumpTy rt d q RNom rs
                        rs2 = bumpTy rt d i RNom rs1
                        rs3 = bumpExpr rt d e rs2
                        rs4 = bumpTy rt d r RNom rs3
                        le4 = rolesLeTrans (bumpExprsMono rt d alts rs4) le
                        le3 = rolesLeTrans (bumpTyMono rt d r RNom rs3) le4
                        le2 = rolesLeTrans (bumpExprMono rt d e rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d i RNom rs1) le2
                     in RECaseR
                            (bumpTyOk rt d q RNom rs sh cl hq le1)
                            (bumpTyOk rt d i RNom rs1 sh cl hi le2)
                            (bumpExprOk rt d e rs2 sh cl he le3)
                            (bumpTyOk rt d r RNom rs3 sh cl hr le4)
                            (bumpAltsROk rt d alts rs4 sh cl altsROk le)
            TyLet hmp hty ha hb _ _ -> case subject of
                ELet mp ty a b ->
                    let rs1 = bumpTy rt d mp RNom rs
                        rs2 = bumpTy rt d ty RNom rs1
                        rs3 = bumpExpr rt d a rs2
                        le3 = rolesLeTrans (bumpExprMono rt (Succ d) b rs3) le
                        le2 = rolesLeTrans (bumpExprMono rt d a rs2) le3
                        le1 = rolesLeTrans (bumpTyMono rt d ty RNom rs1) le2
                     in RELet
                            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
                            (bumpTyOk rt d ty RNom rs1 sh cl hty le2)
                            (bumpExprOk rt d a rs2 sh cl ha le3)
                            (bumpExprOk rt (Succ d) b rs3 sh (CLCons cl) hb le)
            TyFix ha he -> case subject of
                EFix a e ->
                    let rs1 = bumpTy rt d a RNom rs
                        le1 = rolesLeTrans (bumpExprMono rt (Succ d) e rs1) le
                     in REFix (bumpTyOk rt d a RNom rs sh cl ha le1) (bumpExprOk rt (Succ d) e rs1 sh (CLCons cl) he le)
            TyIdxFamily i ka hr -> case subject of
                ETy t ->
                    RETy (bumpTyOk rt d t RNom rs sh cl (KIdxFamily i ka hr) le)
            TyRepIndex _ ht -> case subject of
                ETy t ->
                    RETy (bumpTyOk rt d t RNom rs sh cl ht le)
            TyLit -> case subject of
                ELit _ -> RELit
            TyAbsurd _ _ hr -> case subject of
                EAbsurd r _ ->
                    REAbsurd (bumpRuntimeOk rt d r rs sh cl hr le)
            TySizeOrdLam _ hp _ _ hb -> case subject of
                ESizeOrdLam p b ->
                    let rs1 = bumpTy rt d p RNom rs
                        le1 = rolesLeTrans (bumpExprMono rt (Succ d) b rs1) le
                     in RESizeOrdLam (bumpTyOk rt d p RNom rs sh cl hp le1) (bumpExprOk rt (Succ d) b rs1 sh (CLCons cl) hb le)
            TySizeSubLam ha hb0 _ _ hb -> case subject of
                ESizeSubLam a b0 b ->
                    let rs1 = bumpTy rt d a RNom rs
                        rs2 = bumpTy rt d b0 RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt (Succ d) b rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d b0 RNom rs1) le2
                     in RESizeSubLam
                            (bumpTyOk rt d a RNom rs sh cl ha le1)
                            (bumpTyOk rt d b0 RNom rs1 sh cl hb0 le2)
                            (bumpExprOk rt (Succ d) b rs2 sh (CLCons cl) hb le)
            TySizeOrdApp hf _ -> case subject of
                ESizeOrdApp f _ ->
                    RESizeOrdApp (bumpExprOk rt d f rs sh cl hf le)
            TySizeSubApp hf _ -> case subject of
                ESizeSubApp f _ ->
                    RESizeSubApp (bumpExprOk rt d f rs sh cl hf le)
            TyDelay _ hi hf hg -> case subject of
                EDelay _ i f g ->
                    let rs1 = bumpTy rt d i RNom rs
                        rs2 = bumpTy rt d f RNom rs1
                        le2 = rolesLeTrans (bumpExprMono rt d g rs2) le
                        le1 = rolesLeTrans (bumpTyMono rt d f RNom rs1) le2
                     in REDelay
                            (bumpTyOk rt d i RNom rs sh cl hi le1)
                            (bumpTyOk rt d f RNom rs1 sh cl hf le2)
                            (bumpExprOk rt d g rs2 sh cl hg le)
            TyForce he hj _ -> case subject of
                EForce j _ e ->
                    let rs1 = bumpExpr rt d e rs
                        le1 = rolesLeTrans (bumpTyMono rt d j RNom rs1) le
                     in REForce (bumpTyOk rt d j RNom rs1 sh cl hj le) (bumpExprOk rt d e rs sh cl he le1)
            TyCoerceSize he dsc -> case subject of
                ECoerceSize e sc ->
                    let rs1 = bumpExpr rt d e rs
                        le1 = rolesLeTrans (bumpSizeSubMono rt d sc rs1) le
                     in RECoerceSize (bumpExprOk rt d e rs sh cl he le1) (bumpSizeSubOk rt d sc rs1 sh cl dsc le)
            TyCloseCo dok hb -> case subject of
                ECloseCo tgt body ->
                    let rs1 = bumpCloseCo rt d tgt rs
                        le1 = rolesLeTrans (bumpExprMono rt (Succ d) body rs1) le
                     in RECloseCo (bumpCloseCoOk rt d tgt rs sh cl dok le1) (bumpExprOk rt (Succ d) body rs1 sh (CLCons cl) hb le)
        )

-- | Soundness of 'bumpTys' on existential arguments from 'SlotsOk'.
bumpSlotsOkXs ::
    foreach (rt :: RoleTable) (d :: Nat) (xs :: List Ty) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SlotsOkM m sig g slots xs kos es env ->
    RolesLe (bumpTys rt d xs RNom rs) rsFin ->
    RoleTys rt (prependNom d rsFin) xs RNom
bumpSlotsOkXs rt d !args rs sh cl proof le = case proof of
    SlotsNil -> RTysNil
    SlotsEx hx rest -> case args of
        x : xs ->
            let rs1 = bumpTy rt d x RNom rs
                le1 = rolesLeTrans (bumpTysMono rt d xs RNom rs1) le
             in RTysCons
                    (bumpTyOk rt d x RNom rs sh cl hx le1)
                    (bumpSlotsOkXs rt d xs rs1 sh cl rest le)
    SlotsEq _ rest -> bumpSlotsOkXs rt d args rs sh cl rest le
    SlotsEqR _ rest -> bumpSlotsOkXs rt d args rs sh cl rest le
    SlotsField _ _ rest -> bumpSlotsOkXs rt d args rs sh cl rest le
    SlotsPrim _ rest -> bumpSlotsOkXs rt d args rs sh cl rest le
    SlotsSizeOrd _ rest -> bumpSlotsOkXs rt d args rs sh cl rest le

-- | Soundness of 'bumpExprs' on field expressions from 'SlotsOk'.
bumpSlotsOkEs ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    SlotsOkM m sig g slots xs kos es env ->
    RolesLe (bumpExprs rt d es rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) es
bumpSlotsOkEs rt d !args rs sh cl proof le = case proof of
    SlotsNil -> REsNil
    SlotsEx _ rest -> bumpSlotsOkEs rt d args rs sh cl rest le
    SlotsEq _ rest -> bumpSlotsOkEs rt d args rs sh cl rest le
    SlotsEqR _ rest -> bumpSlotsOkEs rt d args rs sh cl rest le
    SlotsSizeOrd _ rest -> bumpSlotsOkEs rt d args rs sh cl rest le
    SlotsField _ he rest -> case args of
        e : es ->
            let rs1 = bumpExpr rt d e rs
                le1 = rolesLeTrans (bumpExprsMono rt d es rs1) le
             in REsCons
                    (bumpExprOk rt d e rs sh cl he le1)
                    (bumpSlotsOkEs rt d es rs1 sh cl rest le)
    SlotsPrim he rest -> case args of
        e : es ->
            let rs1 = bumpExpr rt d e rs
                le1 = rolesLeTrans (bumpExprsMono rt d es rs1) le
             in REsCons
                    (bumpExprOk rt d e rs sh cl he le1)
                    (bumpSlotsOkEs rt d es rs1 sh cl rest le)

-- | Soundness of 'bumpExprs' on ordinary match alternatives.
bumpAltsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (alts :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    AltsOkM m sig g q alts cs ts hr r ->
    RolesLe (bumpExprs rt d alts rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) alts
bumpAltsOk _ _ [] _ _ _ AltsNil _ = REsNil
bumpAltsOk rt d (alt : alts) rs sh cl (AltsCons _ halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpAltsOk rt d alts rs1 sh cl rest le)

-- | Soundness of 'bumpTys' on the representation list of 'UTupleExprsOkM'.
bumpUTupleRepsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (reps :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    UTupleExprsOkM m sig g reps ts es ->
    RolesLe (bumpTys rt d reps req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) reps req
bumpUTupleRepsOk _ _ [] _ _ _ _ UTupleNil _ = RTysNil
bumpUTupleRepsOk rt d (r : reps) req rs sh cl (UTupleCons hr _ _ rest) le =
    let rs1 = bumpTy rt d r req rs
        le1 = rolesLeTrans (bumpTysMono rt d reps req rs1) le
     in RTysCons
            (bumpTyOk rt d r req rs sh cl hr le1)
            (bumpUTupleRepsOk rt d reps req rs1 sh cl rest le)

-- | Soundness of 'bumpTys' on the element types of 'UTupleExprsOkM'.
bumpUTupleTysOk ::
    foreach (rt :: RoleTable) (d :: Nat) (ts :: List Ty) (req :: Role) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    UTupleExprsOkM m sig g reps ts es ->
    RolesLe (bumpTys rt d ts req rs) rsFin ->
    RoleTys rt (prependNom d rsFin) ts req
bumpUTupleTysOk _ _ [] _ _ _ _ UTupleNil _ = RTysNil
bumpUTupleTysOk rt d (t : ts) req rs sh cl (UTupleCons _ ht _ rest) le =
    let rs1 = bumpTy rt d t req rs
        le1 = rolesLeTrans (bumpTysMono rt d ts req rs1) le
     in RTysCons
            (bumpTyOk rt d t req rs sh cl ht le1)
            (bumpUTupleTysOk rt d ts req rs1 sh cl rest le)

-- | Soundness of 'bumpExprs' on the element expressions of 'UTupleExprsOkM'.
bumpUTupleExprsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (es :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    UTupleExprsOkM m sig g reps ts es ->
    RolesLe (bumpExprs rt d es rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) es
bumpUTupleExprsOk _ _ [] _ _ _ UTupleNil _ = REsNil
bumpUTupleExprsOk rt d (e : es) rs sh cl (UTupleCons _ _ he rest) le =
    let rs1 = bumpExpr rt d e rs
        le1 = rolesLeTrans (bumpExprsMono rt d es rs1) le
     in REsCons
            (bumpExprOk rt d e rs sh cl he le1)
            (bumpUTupleExprsOk rt d es rs1 sh cl rest le)

-- | Soundness of 'bumpExprs' on unboxed-sum alternatives.
bumpUSumAltsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (arms :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    USumAltsOkM m sig g reps ts hr r arms ->
    RolesLe (bumpExprs rt d arms rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) arms
bumpUSumAltsOk _ _ [] _ _ _ USumAltsNil _ = REsNil
bumpUSumAltsOk rt d (arm : arms) rs sh cl (USumAltsCons harm rest) le =
    let rs1 = bumpExpr rt d arm rs
        le1 = rolesLeTrans (bumpExprsMono rt d arms rs1) le
     in REsCons
            (bumpExprOk rt d arm rs sh cl harm le1)
            (bumpUSumAltsOk rt d arms rs1 sh cl rest le)

-- | Soundness of 'bumpExprs' on retained match alternatives.
bumpAltsROk ::
    foreach (rt :: RoleTable) (d :: Nat) (alts :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    AltsROkM m sig g q alts cs ts i dc j r ->
    RolesLe (bumpExprs rt d alts rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) alts
bumpAltsROk _ _ [] _ _ _ AltsRNil _ = REsNil
bumpAltsROk rt d (alt : alts) rs sh cl (AltsRCons _ _ halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpAltsROk rt d alts rs1 sh cl rest le)
bumpAltsROk rt d (alt : alts) rs sh cl (AltsRConsGadt _ _ halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpAltsROk rt d alts rs1 sh cl rest le)

-- | Soundness of 'bumpKinds' at a fixed point.
bumpKindsOk ::
    foreach (rt :: RoleTable) (ks :: List Kind) (rs :: List Role) (rsRev :: List Role) (rsFin :: List Role) (rsRevFin :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen ps rsRevFin ->
    RoleLen ks rs ->
    RoleLen ks rsFin ->
    WfKinds sig ps ks ->
    RolesLe (bumpKinds rt ks rs rsRev) (revAppendRoles rsFin rsRevFin) ->
    RoleKinds rt rsFin ks rsRevFin
bumpKindsOk _ [] [] _ [] _ _ _ RLNil RLNil WfKindsNil _ = RKNil
bumpKindsOk rt (k : ks) (r : rs) rsRev (rFin : rsFin) rsRevFin sh cl (RLCons rl) (RLCons rlFin) (WfKindsCons wk _ rest) le =
    let rsRev1 = bumpKind rt Zero k rsRev
        leFull = rolesLeTrans (bumpKindsMono rt ks rs (r : rsRev1) (r : rsRev1) rl (rolesLeRefl (r : rsRev1))) le
     in case revAppendRolesSuffixLe rs rsFin (r : rsRev1) (rFin : rsRevFin) rl rlFin leFull of
            ListLECons _ leTail ->
                RKCons
                    (bumpKindOk rt Zero k rsRev sh cl wk leTail)
                    (bumpKindsOk rt ks rs (r : rsRev1) rsFin (rFin : rsRevFin) sh (CLCons cl) rl rlFin rest le)

-- | Soundness of 'bumpSlots' at a fixed point.
bumpSlotsOk ::
    foreach (rt :: RoleTable) (d :: Nat) (slots :: List Slot) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen ps (prependNom d rsFin) ->
    WfSlots sig ps slots ->
    RolesLe (bumpSlots rt d slots rs) rsFin ->
    RoleSlots rt (prependNom d rsFin) slots
bumpSlotsOk _ _ [] _ _ _ WfSlotsNil _ = RSNil
bumpSlotsOk rt d (SEx k : slots) rs sh cl (WfSlotsEx wk _ rest) le =
    let rs1 = bumpKind rt d k rs
        le1 = rolesLeTrans (bumpSlotsMono rt (Succ d) slots rs1) le
     in RSEx
            (bumpKindOk rt d k rs sh cl wk le1)
            (bumpSlotsOk rt (Succ d) slots rs1 sh (CLCons cl) rest le)
bumpSlotsOk rt d (SEq k1 k2 (MkEqn l r) : slots) rs sh cl (WfSlotsEq wrk1 wrk2 hl hr _ _ _ _ rest) le =
    let rs1 = bumpKind rt d k1 rs
        rs2 = bumpKind rt d k2 rs1
        rs3 = bumpTy rt d l RNom rs2
        rs4 = bumpTy rt d r RNom rs3
        le4 = rolesLeTrans (bumpSlotsMono rt (Succ d) slots rs4) le
        le3 = rolesLeTrans (bumpTyMono rt d r RNom rs3) le4
        le2 = rolesLeTrans (bumpTyMono rt d l RNom rs2) le3
        le1 = rolesLeTrans (bumpKindMono rt d k2 rs1) le2
     in RSEq
            (bumpResultKindOk rt d k1 rs sh cl wrk1 le1)
            (bumpResultKindOk rt d k2 rs1 sh cl wrk2 le2)
            (bumpTyOk rt d l RNom rs2 sh cl hl le3)
            (bumpTyOk rt d r RNom rs3 sh cl hr le4)
            (bumpSlotsOk rt (Succ d) slots rs4 sh (CLCons cl) rest le)
bumpSlotsOk rt d (SEqR (MkEqn l r) : slots) rs sh cl (WfSlotsEqR hl hr _ _ rest) le =
    let rs1 = bumpTy rt d l RRep rs
        rs2 = bumpTy rt d r RRep rs1
        le2 = rolesLeTrans (bumpSlotsMono rt d slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d r RRep rs1) le2
     in RSEqR
            (bumpTyOk rt d l RRep rs sh cl hl le1)
            (bumpTyOk rt d r RRep rs1 sh cl hr le2)
            (bumpSlotsOk rt d slots rs2 sh cl rest le)
bumpSlotsOk rt d (SPrimField _ : slots) rs sh cl (WfSlotsPrim wf) le = RSPrim (bumpSlotsOk rt d slots rs sh cl wf le)
bumpSlotsOk rt d (SSizeOrd _ _ l r : slots) rs sh cl (WfSlotsSizeOrd hl hr _ _ rest) le =
    let rs1 = bumpTy rt d l RNom rs
        rs2 = bumpTy rt d r RNom rs1
        le2 = rolesLeTrans (bumpSlotsMono rt d slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d r RNom rs1) le2
     in RSSizeOrd
            (bumpTyOk rt d l RNom rs sh cl hl le1)
            (bumpTyOk rt d r RNom rs1 sh cl hr le2)
            (bumpSlotsOk rt d slots rs2 sh cl rest le)
bumpSlotsOk rt d (SField mp f : slots) rs sh cl (WfSlotsField hmp _ hf _ rest) le =
    let rs1 = bumpTy rt d mp RNom rs
        rs2 = bumpTy rt d f (fieldSlotRole slots) rs1
        le2 = rolesLeTrans (bumpSlotsMono rt (Succ d) slots rs2) le
        le1 = rolesLeTrans (bumpTyMono rt d f (fieldSlotRole slots) rs1) le2
     in RSField
            (bumpTyOk rt d mp RNom rs sh cl hmp le1)
            (bumpTyOk rt d f (fieldSlotRole slots) rs1 sh cl hf le2)
            (bumpSlotsOk rt (Succ d) slots rs2 sh (CLCons cl) rest le)

-- | Soundness of 'bumpCons' at a fixed point.
bumpConsOk ::
    foreach (rt :: RoleTable) (cs :: List Con) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen (paramCtx ks) rsFin ->
    WfCons sig ks cs ->
    RolesLe (bumpCons rt cs rs) rsFin ->
    RoleCons rt rsFin cs
bumpConsOk _ [] _ _ _ WfConsNil _ = RCNil
bumpConsOk rt (MkCon slots : cs) rs sh cl (WfConsCons (WfCon wfs) rest) le =
    let rs1 = bumpSlots rt Zero slots rs
        le1 = rolesLeTrans (bumpConsMono rt cs rs1) le
     in RCCons
            (bumpSlotsOk rt Zero slots rs sh cl wfs le1)
            (bumpConsOk rt cs rs1 sh cl rest le)

-- | Soundness of 'stepDecls' at a fixed point.
stepDeclsOk ::
    foreach (rt :: RoleTable) (ds :: List Decl) (rts :: RoleTable) ->
    ShapeDecls sig rt ->
    ShapeDecls ds rts ->
    WfDecls sig ds ->
    RoleTableLe (stepDecls rt ds rts) rts ->
    RolesOk sig rt ds rts
stepDeclsOk _ [] [] _ SDNil WfDeclsNil ListLENil = RolesNil
stepDeclsOk rt (MkDecl ks cs : ds) (rs : rts) sh (SDDecl rl shRest) (WfDeclsCons wks wcs wds) (ListLECons le restLe) =
    let rs1 = bumpKinds rt ks rs []
        resRev = bumpCons rt cs rs1
     in case revRolesInvol resRev of
            Refl ->
                let leRev = revRolesLe le
                    leKinds = rolesLeTrans (bumpConsMono rt cs rs1) leRev
                 in RolesDecl
                        (bumpKindsOk rt ks rs [] rs [] sh CLNil rl rl wks leKinds)
                        (bumpConsOk rt cs rs1 sh (paramCtxLen ks rs rl) wcs leRev)
                        (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkCoDecl ks cs : ds) (rs : rts) sh (SDCoDecl rl shRest) (WfDeclsCoCons wks wcs wds) (ListLECons le restLe) =
    let rs1 = bumpKinds rt ks rs []
        resRev = bumpCons rt cs rs1
     in case revRolesInvol resRev of
            Refl ->
                let leRev = revRolesLe le
                    leKinds = rolesLeTrans (bumpConsMono rt cs rs1) leRev
                 in RolesCoDecl
                        (bumpKindsOk rt ks rs [] rs [] sh CLNil rl rl wks leKinds)
                        (bumpConsOk rt cs rs1 sh (paramCtxLen ks rs rl) wcs leRev)
                        (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkFamilyDecl ks _ _ : ds) (rs : rts) sh (SDFamily _ shRest) (WfDeclsFamily _ _ _ wds) (ListLECons le restLe) =
    case aboveNominal ks rs le of Refl -> RolesFamily (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkIdxFamilyDecl ks _ _ _ : ds) (rs : rts) sh (SDIdxFamily _ shRest) (WfDeclsIdxFamily _ _ _ _ _ wds) (ListLECons le restLe) =
    case aboveNominal ks rs le of Refl -> RolesIdxFamily (stepDeclsOk rt ds rts sh shRest wds restLe)
stepDeclsOk rt (MkNewDecl ks rep : ds) (rs : rts) sh (SDNew rl shRest) (WfDeclsNew (WfNew wks hrep _) wds) (ListLECons le restLe) =
    let rs1 = bumpKinds rt ks rs []
        resRev = bumpTy rt Zero rep RRep rs1
     in case revRolesInvol resRev of
            Refl ->
                let leRev = revRolesLe le
                    leKinds = rolesLeTrans (bumpTyMono rt Zero rep RRep rs1) leRev
                 in RolesNew
                        (bumpKindsOk rt ks rs [] rs [] sh CLNil rl rl wks leKinds)
                        (bumpTyOk rt Zero rep RRep rs1 sh (paramCtxLen ks rs rl) hrep leRev)
                        (stepDeclsOk rt ds rts sh shRest wds restLe)

-- | Decide equality of two comparable roles.
decEqRoleLe :: foreach (a :: Role) (b :: Role) -> RoleLe a b -> Dec (a :~: b)
decEqRoleLe RPhant RPhant _ = Yes Refl
decEqRoleLe RPhant RRep _ = No (\case {})
decEqRoleLe RPhant RNom _ = No (\case {})
decEqRoleLe RRep RRep _ = Yes Refl
decEqRoleLe RRep RNom _ = No (\case {})
decEqRoleLe RNom RNom _ = Yes Refl
decEqRoleLe RRep RPhant (MkRoleLe g) = case g of {}
decEqRoleLe RNom RPhant (MkRoleLe g) = case g of {}
decEqRoleLe RNom RRep (MkRoleLe g) = case g of {}

-- | Higher roles have less or equal slack.
roleSlackLe :: foreach (a :: Role) (b :: Role) -> RoleLe a b -> LE (roleSlack b) (roleSlack a)
roleSlackLe RPhant RPhant _ = LESucc (LESucc LEZero)
roleSlackLe RPhant RRep _ = LESucc LEZero
roleSlackLe RPhant RNom _ = LEZero
roleSlackLe RRep RRep _ = LESucc LEZero
roleSlackLe RRep RNom _ = LEZero
roleSlackLe RNom RNom _ = LEZero
roleSlackLe RRep RPhant (MkRoleLe g) = case g of {}
roleSlackLe RNom RPhant (MkRoleLe g) = case g of {}
roleSlackLe RNom RRep (MkRoleLe g) = case g of {}

-- | Strictly higher roles have strictly smaller slack.
roleSlackStrict :: foreach (a :: Role) (b :: Role) -> RoleLe a b -> Not (a :~: b) -> LTNat (roleSlack b) (roleSlack a)
roleSlackStrict RPhant RPhant _ neq = absurd (neq Refl)
roleSlackStrict RPhant RRep _ _ = LESucc (LESucc LEZero)
roleSlackStrict RPhant RNom _ _ = LESucc LEZero
roleSlackStrict RRep RRep _ neq = absurd (neq Refl)
roleSlackStrict RRep RNom _ _ = LESucc LEZero
roleSlackStrict RNom RNom _ neq = absurd (neq Refl)
roleSlackStrict RRep RPhant (MkRoleLe g) _ = case g of {}
roleSlackStrict RNom RPhant (MkRoleLe g) _ = case g of {}
roleSlackStrict RNom RRep (MkRoleLe g) _ = case g of {}

-- | The invariant-guarded finite-height role-inference system for @sig@.
roleSys ::
    foreach (sig :: Sig) ->
    InvFiniteHeightSystem
        RoleTable
        (\rt -> ShapeDecls sig rt)
        (\q -> RolesSig sig q)
        RoleTableLe
        (\rt -> stepDecls rt sig rt)
        (listSlack (listSlack roleSlack))
roleSys sig =
    MkInvFiniteHeightSystem
        (\rt -> Reveal (stepDecls rt sig rt) Refl)
        (\rt -> Reveal (listSlack (listSlack roleSlack) rt) Refl)
        (\rt sh -> shapeLe sh (stepDeclsMono rt sig rt sh))
        (\rt sh -> stepDeclsMono rt sig rt sh)
        (\rt _ ok' le -> stepDeclsLe rt sig rt le le ok')
        (\rt1 rt2 _ _ le -> listDecEqLe (listDecEqLe decEqRoleLe) rt1 rt2 le)
        ( \rt1 rt2 _ _ le neq ->
            listSlackStrict
                (listSlack roleSlack)
                (\rs -> Reveal (listSlack roleSlack rs) Refl)
                (listDecEqLe decEqRoleLe)
                (listSlackLe roleSlack (\r -> Reveal (roleSlack r) Refl) roleSlackLe)
                (listSlackStrict roleSlack (\r -> Reveal (roleSlack r) Refl) decEqRoleLe roleSlackLe roleSlackStrict)
                rt1
                rt2
                le
                neq
        )

{- | Infer the least sound role table for a well-formed signature, together
with its soundness and minimality proofs. See Note [Least sound role table].
-}
inferLeastRoles :: foreach (sig :: Sig) -> WfSig sig -> HasLeastRoles sig
inferLeastRoles sig ws =
    case invLeastPrefixedPoint (roleSys sig) (initRoles sig) (initRolesShape sig) (\ok' -> initRolesLe sig ok') of
        Pair fp (MkIsInvLeastPrefixedPoint shFp eqFp isLe) ->
            case eqFp of
                Refl ->
                    HasLeastRoles
                        fp
                        (MkLeastRoles (stepDeclsOk fp sig fp shFp shFp ws (roleTableLeRefl fp)) (\ok' -> isLe ok'))

-- | Infer nominal roles in each typed literal alternative.
bumpLitBranches ::
    foreach (rt :: RoleTable) (d :: Nat) (alts :: List Expr) (rs :: List Role) ->
    ShapeDecls sig rt ->
    CtxLen g (prependNom d rsFin) ->
    LitBranchesM m sig g ks alts r ->
    RolesLe (bumpExprs rt d alts rs) rsFin ->
    RoleExprs rt (prependNom d rsFin) alts
bumpLitBranches _ _ [] _ _ _ LBNil _ = REsNil
bumpLitBranches rt d (alt : alts) rs sh cl (LBCons halt rest) le =
    let rs1 = bumpExpr rt d alt rs
        le1 = rolesLeTrans (bumpExprsMono rt d alts rs1) le
     in REsCons
            (bumpExprOk rt d alt rs sh cl halt le1)
            (bumpLitBranches rt d alts rs1 sh cl rest le)
